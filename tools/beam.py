#!/usr/bin/env python3
"""Run the pinned lean-beam on this checkout, here or on another host.

lean-beam keeps a Lean server warm, so goals, diagnostics and trial tactics come back
without a rebuild. It helps to write proofs. It does not accept them: `make proof`,
`make proof-real`, the axiom audits and leanchecker do.

  tools/beam.py install                 build the pinned commit into the user's cache
  tools/beam.py start [--real]          start a session for AsIf, or for real/ with Mathlib
  tools/beam.py sync AsIf/Foo.lean      any lean-beam command. A path under real/ selects real/
  tools/beam.py stop [--real]           stop that session
  tools/beam.py pause REASON | resume   stop all sessions of the host and refuse new ones
  tools/beam.py status                  sessions, pause and pin of the host
  tools/beam.py forget                  drop the build outputs that lean-beam saved
  tools/beam.py seed                    copy the build outputs of the default workspace here
  tools/beam.py mcp [--toolset core]    serve MCP on stdio for a client on this host
  tools/beam.py --host y COMMAND ...    the same on host y, through rex, after copying the
                                        named Lean file to the workspace of the same name

A session stops by itself on `pause`, after --minutes, and when a zlock quiet lease waits.
"""

from __future__ import annotations

import argparse
import base64
import contextlib
import fcntl
import hashlib
import json
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import threading
import time
from collections.abc import Callable, Generator
from pathlib import Path
from typing import Any

if __package__:
    from tools import zlock
else:
    import zlock

REPOSITORY = "https://github.com/leanprover/lean-beam"
REVISION = "01079ce9225eaa5ec16e1c9ce381696983d5e072"

ROOT = Path(__file__).resolve().parents[1]
CACHE = Path(
    os.environ.get("AS_IF_BEAM_HOME") or Path.home() / ".cache/as-if/lean-beam"
)
HOLD = CACHE / "hold"
OWNERS = CACHE / "owners"
LEDGER = Path(".lake/build/beam-saved.json")
REX_SESSION = os.environ.get("AS_IF_REX_SESSION", "as-if-beam")

# Hosts that time benchmarks in the first part of every hour. A Lean server may start there
# from the first minute named, and is asked to stop at the second, which can take a minute.
QUIET = {"z": (40, 56)}

# Where a command of lean-beam names its Lean file.
PATH_ARGUMENT = {
    "goals": 1,
    "todo": 0,
    "run-at": 0,
    "run-at-handle": 0,
    "run-with": 0,
    "run-with-linear": 0,
    "release": 0,
    "hover": 0,
    "signature-help": 0,
    "definition": 0,
    "references": 0,
    "document-symbols": 0,
    "update": 0,
    "sync": 0,
    "refresh": 0,
    "save": 0,
    "close": 0,
    "close-save": 0,
}
NO_PATH = {"workspace-symbols", "open-files", "stats", "doctor", "cancel", "recover"}
NO_SESSION = {"doctor", "recover"}
SAVES = {"save", "close-save"}
GRACE = 40
STDIN = 0


def fail(message: str) -> SystemExit:
    return SystemExit(f"beam: {message}")


def toolchain(root: Path = ROOT) -> str:
    return (root / "lean-toolchain").read_text().strip()


def prefix(revision: str = REVISION, lean: str | None = None) -> Path:
    version = (lean or toolchain()).rsplit(":", 1)[-1]
    return CACHE / f"{revision[:12]}-{version}"


def refusal(host: str, minute: int, hold: Path | None = None) -> str | None:
    """Say why no Lean server may start now, or None."""
    try:
        return f"paused: {(hold or HOLD).read_text().strip()}"
    except FileNotFoundError:
        pass
    if host in QUIET:
        first, last = QUIET[host]
        if not first <= minute < last:
            return (
                f"{host} is quiet for benchmarks. Lean servers may run there from "
                f":{first:02} to :{last:02}. Use --host with a Mac instead"
            )
    return None


def seconds_left(host: str, minute: int, second: int, minutes: float) -> float:
    """How long a session may live: --minutes, or less where the host has a schedule."""
    limit = minutes * 60
    if host in QUIET:
        limit = min(limit, (QUIET[host][1] - minute) * 60 - second)
    return limit


def hostname() -> str:
    return platform.node().split(".", 1)[0]


def check_allowed() -> None:
    if reason := refusal(hostname(), time.localtime().tm_min):
        raise fail(reason)


def locate(name: str, cwd: Path, root: Path = ROOT) -> tuple[Path, str]:
    """Return the Lake project that owns a Lean file, and the file's path inside it."""
    path = Path(os.path.normpath(cwd / name))
    if not path.is_file():
        path = Path(os.path.normpath(root / name))
    try:
        relative = path.relative_to(root)
    except ValueError:
        raise fail(f"{name} is outside {root}") from None
    if relative.suffix != ".lean":
        raise fail(f"{name} is not a Lean file")
    if relative.parts[0] == "real":
        return root / "real", str(relative.relative_to("real"))
    return root, str(relative)


# What lean-beam saved. Lake takes such a module for its own build output and does not
# elaborate it again, so tools/lean_build.py builds inside building(), which drops it first.
# Each project keeps its list in its build folder, so that every copy of the modules has it.


@contextlib.contextmanager
def ledger_lock(project: Path) -> Generator[Path]:
    ledger = project / LEDGER
    ledger.parent.mkdir(parents=True, exist_ok=True)
    descriptor = zlock._open_lock(ledger.with_suffix(".lock"))
    try:
        fcntl.flock(descriptor, fcntl.LOCK_EX)
        yield ledger
    finally:
        os.close(descriptor)


def saved(project: Path) -> list[str]:
    ledger = project / LEDGER
    return json.loads(ledger.read_text()) if ledger.is_file() else []


def note_save(project: Path, module: str) -> None:
    with ledger_lock(project) as ledger:
        if module not in (entries := saved(project)):
            partial = ledger.with_suffix(".partial")
            partial.write_text(json.dumps([*entries, module]) + "\n")
            partial.replace(ledger)


def outputs(project: Path, module: str) -> list[Path]:
    """Every build output of one module. AsIf/Exp.lean does not match AsIf/Exp2."""
    stem = Path(module).with_suffix("")
    return [
        path
        for kind in ("lib/lean", "ir")
        for path in (project / ".lake/build" / kind / stem.parent).glob(
            f"{stem.name}.*"
        )
        if path.is_file()
    ]


def forget(project: Path) -> int:
    """Delete what lean-beam saved. Only inside building(), when no session can save."""
    if not saved(project):
        return 0
    with ledger_lock(project) as ledger:
        for module in (entries := saved(project)):
            if module.startswith("since "):  # an MCP server: its saves are not listed
                since = float(module.split()[1])
                for path in (project / ".lake/build").rglob("*"):
                    # The list goes last, so that an interrupted run is repeated.
                    ours = path.name.startswith(ledger.stem)
                    if path.is_file() and not ours and path.stat().st_mtime >= since:
                        path.unlink()
            else:
                for path in outputs(project, module):
                    path.unlink()
        ledger.unlink()
    return len(entries)


@contextlib.contextmanager
def apart(root: Path) -> Generator[None]:
    """Keep the sessions of a checkout out."""
    held: list[int] = []
    try:
        for project in (root, root / "real"):
            # Where lean-beam never ran there is no such folder, and nothing to keep out.
            if OWNERS.is_dir():
                held.append(zlock._open_lock(owner_file(project)))
                if not share(held[-1]):
                    raise fail(f"stop the lean-beam session of {project} first")
        yield
    finally:
        for descriptor in held:
            os.close(descriptor)


@contextlib.contextmanager
def building(root: Path = ROOT) -> Generator[int]:
    """Keep sessions out during a build, and drop what they saved before it."""
    with apart(root):
        yield forget(root) + forget(root / "real")


# Sessions. One supervisor process owns one lean-beam process and is its only parent. It
# holds the lock of the project alone. Builds, and whoever looks, share that lock.


def owner_file(project: Path) -> Path:
    return OWNERS / hashlib.sha256(str(project.resolve()).encode()).hexdigest()[:16]


def share(descriptor: int) -> bool:
    try:
        fcntl.flock(descriptor, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except BlockingIOError:
        return False
    return True


def owner(project: Path) -> dict[str, Any] | None:
    """The live supervisor of a project. Its lock goes away with it, however it ends."""
    path = owner_file(project)
    if not path.is_file():
        return None
    descriptor = os.open(path, os.O_RDONLY)
    try:
        # Read twice: a new supervisor replaces the record of a dead one after it locks.
        seen = None
        while not share(descriptor):
            text = path.read_text()
            if text and text == seen:
                return json.loads(text)
            seen = text
            time.sleep(0.05)
        return None
    finally:
        os.close(descriptor)


def records() -> list[dict[str, Any]]:
    """What supervisors wrote. One that ended in order has emptied its file."""
    if not OWNERS.is_dir():
        return []
    texts = [path.read_text() for path in OWNERS.iterdir() if path.is_file()]
    return [json.loads(text) for text in texts if text]


def owners() -> list[dict[str, Any]]:
    return [live for entry in records() if (live := owner(Path(entry["root"])))]


def environment() -> dict[str, str]:
    return dict(
        os.environ, BEAM_SESSION_ROOT=str(CACHE / "sessions"), BEAM_PROGRESS="0"
    )


def binary(name: str = "lean-beam") -> str:
    path = prefix() / "bin" / name
    if not path.exists():
        raise fail("not installed for this pin. Run tools/beam.py install")
    return str(path)


def settle(project: Path) -> None:
    """End a lean-beam that has lost its supervisor, and wait until it is gone."""
    client(project, "stop", capture_output=True)
    limit = time.monotonic() + 30
    while True:
        reply = client(project, "status", capture_output=True, text=True).stdout
        if '"state":"absent"' in reply:
            return
        if time.monotonic() > limit:
            raise fail(f"{project} lost its supervisor and does not stop: {reply}")
        time.sleep(0.5)


def supervise(
    project: Path,
    command: list[str],
    minutes: float,
    *,
    env: dict[str, str] | None = None,
    end: str = "term",
) -> int:
    """Run one child until it ends, is stopped, or may no longer run.

    `end` says how the child is asked to stop: `term` signals it, `group` signals it and
    what it started, and `eof` closes its standard input, which this process relays.
    """
    check_allowed()
    stop = False

    def ask_to_stop(_signum: int, _frame: Any) -> None:
        nonlocal stop
        stop = True

    for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signum, ask_to_stop)
    OWNERS.mkdir(parents=True, exist_ok=True)
    lock = zlock._open_lock(owner_file(project))
    # Whoever looks shares this lock for a moment, so try for a second.
    if not zlock._acquire_blocking(lock, time.monotonic() + 1, 0.05):
        os.close(lock)
        raise fail(f"{project} has a session already, or a build runs there")
    slot: list[int] = []
    child = None
    try:
        stale = zlock._read_text(owner_file(project))
        root = str(project.resolve())
        entry = {"root": root, "pid": os.getpid(), "command": command}
        zlock._write_meta(lock, entry)
        if stale and json.loads(stale)["command"][-1] == "serve":
            settle(project)
        locks = zlock.default_lock_dir()
        if hostname() in QUIET:
            owned = {"command": "tools/beam.py"}
            slot, reason = zlock.acquire(locks, "build", wait=0, owner=owned)
            if not slot:
                raise fail(f"no build slot: {reason}")
        # `pause` writes its file and then reads the records. This is the other order, so
        # one of the two always sees the other.
        check_allowed()
        now = time.localtime()
        left = seconds_left(hostname(), now.tm_min, now.tm_sec, minutes)
        deadline = time.monotonic() + left
        child = subprocess.Popen(
            command,
            env=env or environment(),
            start_new_session=True,
            stdin=subprocess.PIPE if end == "eof" else None,
            stdout=sys.stderr if end == "group" else None,
        )
        zlock._write_meta(lock, {**entry, "child": child.pid})
        hang_up = relay(child) if end == "eof" else None
        while child.poll() is None:
            gate = zlock.probe_status(locks)["held"].get("gate", {}) if slot else {}
            why = (
                "asked to stop"
                if stop
                else "time is up"
                if time.monotonic() >= deadline
                else "paused"
                if HOLD.exists()
                else "a quiet lease waits"
                if gate.get("mode") == "quiet"
                else ""
            )
            if why:
                print(f"beam: stopping {project}: {why}", file=sys.stderr, flush=True)
                return finish(child, end, hang_up)
            time.sleep(0.5)
        return child.returncode
    finally:
        if child is not None and child.poll() is None:
            finish(child, end, None)
        os.ftruncate(lock, 0)
        os.close(lock)
        zlock._clear_and_close(slot)


def relay(child: subprocess.Popen[bytes]) -> Callable[[], None]:
    """Pass standard input on to the child. The result closes the child's end."""
    pipe, guard = child.stdin, threading.Lock()
    assert pipe is not None

    def hang_up() -> None:
        # A child that reads no more blocks copy() with the guard held. finish() kills it.
        if guard.acquire(timeout=2):
            with contextlib.suppress(OSError):
                pipe.close()
            guard.release()

    def copy() -> None:
        while data := os.read(STDIN, 1 << 16):
            with guard:
                if pipe.closed:
                    return
                try:
                    pipe.write(data)
                    pipe.flush()
                except OSError:
                    return
        hang_up()

    threading.Thread(target=copy, daemon=True).start()
    return hang_up


def finish(
    child: subprocess.Popen[bytes], end: str, hang_up: Callable[[], None] | None
) -> int:
    """Ask the child to end. After GRACE, kill it and the rest of its process group."""
    if hang_up:
        hang_up()
    elif end == "group":
        os.killpg(child.pid, signal.SIGTERM)
    else:
        child.terminate()
    try:
        return child.wait(GRACE)
    except subprocess.TimeoutExpired:
        print(f"beam: no end after {GRACE} s, killing it", file=sys.stderr, flush=True)
        # The child leads this group and has not been waited for, so the number is its own.
        os.killpg(child.pid, signal.SIGKILL)
        return child.wait()


def client(project: Path, *arguments: str, **options: Any) -> Any:
    return subprocess.run(
        [binary(), "--root", str(project), *arguments],
        env=environment(),
        check=False,
        **options,
    )


def start(project: Path, minutes: float) -> int:
    """Start a detached session and wait until it answers."""
    check_allowed()
    binary()
    if live := owner(project):
        print(json.dumps({**live, "state": "already running"}))
        return 0
    log = CACHE / "logs" / f"{owner_file(project).name}.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    arguments = ["serve", "--minutes", str(minutes)]
    if project != ROOT:
        arguments.append("--real")
    begun = time.monotonic()
    with log.open("w") as output:
        child = subprocess.Popen(
            [sys.executable, "-B", __file__, *arguments],
            stdin=subprocess.DEVNULL,
            stdout=output,
            stderr=output,
            start_new_session=True,
        )
    while child.poll() is None:
        # Without a child in the record, an older lean-beam may be the one that answers.
        up = "child" in (owner(project) or {})
        reply = client(project, "status", capture_output=True, text=True).stdout
        if up and '"state":"running"' in reply:
            seconds = round(time.monotonic() - begun, 1)
            print(json.dumps({"root": str(project), "ready_after_s": seconds}))
            return 0
        time.sleep(0.5)
    sys.stderr.write(log.read_text())
    return child.returncode or 1


def stop(projects: list[Path]) -> int:
    """End the sessions of these projects, and wait until they are gone."""
    ended, failed = [], []
    for project in projects:
        if live := owner(project):
            # The lock proves that this very process is alive, so the number is not stale.
            os.kill(live["pid"], signal.SIGTERM)
        elif left := [e for e in records() if e["root"] == str(project.resolve())]:
            try:
                if left[0]["command"][-1] == "serve":
                    settle(project)
            except SystemExit as error:
                failed.append(str(error))
                continue
            owner_file(project).write_text("")
        else:
            continue
        ended.append(str(project))
    limit = time.monotonic() + 60
    while rest := [name for name in ended if owner(Path(name))]:
        if time.monotonic() > limit:
            failed.append(f"beam: still running after 60 s: {', '.join(rest)}")
            break
        time.sleep(0.2)
    print(json.dumps({"stopped": [name for name in ended if name not in rest]}))
    if failed:
        raise SystemExit("\n".join(failed))
    return 0


def status() -> dict[str, Any]:
    return {
        "host": hostname(),
        "pin": REVISION,
        "toolchain": toolchain(),
        "installed": (prefix() / "bin/lean-beam").exists(),
        "sessions": owners(),
        "refused": refusal(hostname(), time.localtime().tm_min),
        "saved_modules": len(saved(ROOT)) + len(saved(ROOT / "real")),
    }


# Installation. Nothing goes to ~/.local/bin, to an agent's settings or to elan.


def install() -> int:
    check_allowed()
    lean, home = toolchain(), prefix()
    if toolchain(ROOT / "real") != lean:
        raise fail("lean-toolchain and real/lean-toolchain differ")
    source = home / "src"
    source.mkdir(parents=True, exist_ok=True)
    git = ["git", "-C", str(source)]
    subprocess.run([*git, "init", "-q"], check=True)
    subprocess.run([*git, "fetch", "-q", "--depth=1", REPOSITORY, REVISION], check=True)
    subprocess.run([*git, "checkout", "-q", "--detach", REVISION], check=True)
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output([*git, "status", "--porcelain"], text=True)
    if head != REVISION or dirty:
        raise fail(f"{source} is not a clean checkout of {REVISION}")
    if lean not in (source / "validated-lean-toolchains").read_text().split():
        raise fail(f"lean-beam {REVISION[:12]} is not validated for {lean}")
    elan = shutil.which("elan")
    if not elan:
        raise fail("no elan on PATH. Enter the Nix shell")
    present = subprocess.check_output([elan, "toolchain", "list"], text=True)
    if lean not in present.split():
        raise fail(f"elan does not have {lean}. Run `lean --version` in the checkout")
    path = os.environ["PATH"]
    if sys.platform == "darwin":
        # The installer runs `mv -h`, which the GNU tools of the Nix shell do not have.
        path = f"/usr/bin:/bin:/usr/sbin:/sbin:{Path(elan).parent}"
    keep = ("HOME", "USER", "TMPDIR", "ELAN_HOME", "LEAN_NUM_THREADS")
    # Under the supervisor, so that a pause and the schedule of the host end it too.
    code = supervise(
        home,
        [str(source / "scripts/install-beam.sh"), "--dont-ask", "--toolchain", lean],
        60,
        env={
            **{name: os.environ[name] for name in keep if name in os.environ},
            "PATH": path,
            "BEAM_INSTALL_ROOT": str(home / "root"),
            "BEAM_BIN_HOME": str(home / "bin"),
            "LAKE_CACHE_DIR": str(home / "lake-cache"),
        },
        end="group",
    )
    if code:
        raise fail(f"the installer ended with {code}")
    version = subprocess.check_output([binary(), "--version"], text=True)
    if f"source commit: {REVISION}" not in version:
        raise fail(f"the installed commands name another commit:\n{version}")
    print(json.dumps({"installed": str(home), "toolchain": lean, "commit": head}))
    return 0


def seed(root: Path = ROOT) -> int:
    """Copy build outputs from the default workspace. On APFS and btrfs they share blocks."""
    check_allowed()
    source = Path(
        subprocess.check_output(
            ["jj", "workspace", "root", "--name", "default"], cwd=root, text=True
        ).strip()
    )
    if source.resolve() == root.resolve():
        raise fail("this is the default workspace")
    copy = ["cp", "-a", "--reflink=auto"]
    if sys.platform == "darwin":
        copy = ["/bin/cp", "-Rcp"]
    with apart(source):
        for part in (".lake", "real/.lake"):
            if not (source / part).is_dir() or (root / part).exists():
                print(
                    f"beam: {part}: nothing to copy, or already here", file=sys.stderr
                )
                continue
            subprocess.run([*copy, str(source / part), str(root / part)], check=True)
            print(json.dumps({"seeded": part, "from": str(source)}), flush=True)
    return 0


# Another host. rex carries the command, and base64 keeps the terminal out of the reply.

MARK = "@@beam@@"


def remote_script(
    workspace: str, arguments: list[str], stdin: bytes | None = None
) -> str:
    command = shlex.join(["python3", "-B", "tools/beam.py", *arguments])
    feed = "</dev/null" if stdin is None else '<"$t/in"'
    text = base64.b64encode(stdin or b"").decode()
    return "\n".join(
        [
            f"cd ~/code/worktrees/{shlex.quote(workspace)} || exit 1",
            "export DIRENV_LOG_FORMAT=; t=$(mktemp -d) || exit 1",
            f'printf %s {text} | base64 -d >"$t/in"',
            # The default checkout is the one that the user approved for direnv.
            f'direnv exec ~/code/as-if {command} {feed} >"$t/out" 2>"$t/err"; s=$?',
            f'for f in out err; do echo {MARK}; base64 <"$t/$f"; done; echo {MARK}',
            'rm -r "$t"; exit $s',
        ]
    )


def remote_reply(screen: str) -> tuple[bytes, bytes]:
    parts = screen.split(MARK)
    if len(parts) != 4:
        raise fail(f"no reply from the host:\n{screen[-2000:]}")
    out, err = (base64.b64decode("".join(part.split())) for part in parts[1:3])
    return out, err


def rex(host: str, *arguments: str, **options: Any) -> Any:
    return subprocess.run(
        ["rex", "-S", host, *arguments],
        check=False,
        capture_output=True,
        text=True,
        **options,
    )


def push(host: str, workspace: str, files: list[str]) -> None:
    """Copy Lean files to the same place in the workspace on the host."""
    for name in files:
        target = f":code/worktrees/{workspace}/{name}"
        done = rex(host, "cp", "-s", REX_SESSION, str(ROOT / name), target)
        if done.returncode:
            raise fail(f"could not copy {name} to {host}: {done.stderr.strip()}")


def remote(host: str, workspace: str, arguments: list[str]) -> int:
    if host == hostname():
        raise fail(f"this is {host}. Leave out --host")
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", workspace):
        raise fail(f"bad workspace name {workspace!r}")
    if rex(host, "session", "inspect", REX_SESSION).returncode:
        made = rex(host, "new", REX_SESSION, "--json")
        if made.returncode:
            raise fail(f"{host} does not answer: {made.stderr.strip()}")
    if arguments[0] == "push":
        files = []
        for name in arguments[1:]:
            project, inside = locate(name, Path.cwd())
            files.append(str((project / inside).relative_to(ROOT)))
        push(host, workspace, files)
        print(json.dumps({"pushed": files, "to": f"{host}:{workspace}"}))
        return 0
    if arguments[0] in PATH_ARGUMENT:
        at = 1 + PATH_ARGUMENT[arguments[0]]
        if len(arguments) <= at:
            raise fail(f"{arguments[0]} needs a Lean file")
        project, inside = locate(arguments[at], Path.cwd())
        arguments = list(arguments)
        arguments[at] = str((project / inside).relative_to(ROOT))
        if (ROOT / arguments[at]).is_file():
            push(host, workspace, [arguments[at]])
    if "--text-file" in arguments or "--handle-file" in arguments:
        raise fail("send text and handles over standard input when you use --host")
    reads = "--stdin" in arguments or "-" in arguments
    script = remote_script(
        workspace, arguments, sys.stdin.buffer.read() if reads else None
    )
    ran = rex(
        host, "run", "-s", REX_SESSION, "--label", f"beam {arguments[0]}", "--keep-open",
        "--focus=false", "--json", "--wait", "--", "sh", "-c", script,
    )  # fmt: skip
    try:
        block = json.JSONDecoder().raw_decode(ran.stdout)[0]["block_ids"][0]
    except (ValueError, KeyError, IndexError):
        raise fail(f"{host} did not run the command: {ran.stderr.strip()}") from None
    seen = rex(host, "capture", "-s", REX_SESSION, "-b", block, "--trim", "--unwrap")
    rex(host, "block", "close", "-s", REX_SESSION, block)
    out, err = remote_reply(seen.stdout)
    sys.stderr.buffer.write(err)
    sys.stderr.flush()
    sys.stdout.buffer.write(out)
    sys.stdout.flush()
    return ran.returncode


def forward(arguments: list[str], real: bool) -> int:
    """Run a lean-beam command against the session of the project that owns its file."""
    name = arguments[0]
    if name in PATH_ARGUMENT:
        at = 1 + PATH_ARGUMENT[name]
        if len(arguments) <= at:
            raise fail(f"{name} needs a Lean file")
        project, arguments[at] = locate(arguments[at], Path.cwd())
        if name in SAVES:
            note_save(project, arguments[at])
    elif name in NO_PATH:
        project = ROOT / "real" if real else ROOT
    else:
        raise fail(f"unknown command {name!r}. See tools/beam.py --help")
    if name not in NO_SESSION and not owner(project):
        flag = " --real" if project != ROOT else ""
        raise fail(f"no session. Run tools/beam.py start{flag}")
    return client(project, *arguments).returncode


def main(argv: list[str] | None = None) -> int:
    arguments = list(sys.argv[1:] if argv is None else argv)
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--host", help="run on this rex host")
    parser.add_argument("--workspace", default=ROOT.name, help="workspace on the host")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    options = parser.parse_args(arguments)
    if not options.command:
        parser.error("name a command")
    if options.host:
        return remote(options.host, options.workspace, options.command)

    name, *rest = options.command
    if name in ("start", "serve", "mcp", "stop"):
        own = argparse.ArgumentParser(prog=f"tools/beam.py {name}")
        if name == "mcp":
            own.add_argument("--toolset", choices=("core", "full"), default="core")
        else:
            own.add_argument("--real", action="store_true", help="the project in real/")
        if name != "stop":
            own.add_argument(
                "--minutes", type=float, default=480, help="longest life (default 480)"
            )
        chosen = own.parse_args(rest)
        if name == "mcp":
            check_allowed()
            for project in (ROOT, ROOT / "real"):
                note_save(project, f"since {time.time()}")
            command = [binary("lean-beam-mcp"), "--toolset", chosen.toolset]
            return supervise(ROOT, command, chosen.minutes, end="eof")
        project = ROOT / "real" if chosen.real else ROOT
        if name == "stop":
            return stop([project])
        if name == "start":
            return start(project, chosen.minutes)
        command = [binary(), "--root", str(project), "serve"]
        return supervise(project, command, chosen.minutes)
    if name == "pause":
        HOLD.parent.mkdir(parents=True, exist_ok=True)
        HOLD.write_text((" ".join(rest) or "no reason given") + "\n")
        return stop([Path(entry["root"]) for entry in records()])
    if name == "resume":
        HOLD.unlink(missing_ok=True)
        print(json.dumps({"resumed": hostname()}))
        return 0
    if name == "status":
        print(json.dumps(status(), indent=2))
        return 0
    if name == "install":
        return install()
    if name == "forget":
        with building() as forgotten:
            print(json.dumps({"forgotten": forgotten}))
        return 0
    if name == "seed":
        return seed()
    real = "--real" in rest and name in NO_PATH
    return forward([name, *(a for a in rest if not (real and a == "--real"))], real)


if __name__ == "__main__":
    raise SystemExit(main())
