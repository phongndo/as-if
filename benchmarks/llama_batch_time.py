"""Time whole models: one order of additions against llama.cpp, a minimal repair and ik_llama.cpp.

See llama-batch-plan.md. The programs come from benchmarks/llama_batch/build.sh. A group is one
model with one number of threads. It is timed in rounds with fresh processes. Each round is a session
of its own with every limit of the host, and leaves its raw rows in a directory. The same command,
repeated, runs the rounds that are missing. --check rehearses the first block of each baseline with
the same limits. Nothing here prints a time. llama_batch_evidence.py joins the rounds.
"""

import argparse
import csv
import gzip
import hashlib
import json
import os
import random
import shutil
import signal
import subprocess
import sys
import time
from contextlib import ExitStack
from pathlib import Path
from typing import NamedTuple

from trial import Session, command, digest

BUILD = Path("build/llama-batch")
MODELS = Path(".local/refs")  # files or links with the names in FILES
NEW = "one-order"
# Program, environment, and whether the words may not depend on the batch or the threads
ARMS = {
    NEW: ("one-order", {"GGML_CPU_ONE_ORDER": "1"}, True),
    "stock": ("stock", {}, False),
    "minimal": ("minimal", {"GGML_CPU_TILED_MM": "0"}, True),
    "ik": ("ik", {}, False),
    "single": ("stock", {"UBATCH": "1"}, False),
}
FILES = {
    "8b": ("Qwen3-8B-Q4_K_M.gguf", "d98cdcbd03e17ce47681435b5150e34c1417f50b5c0019dd560e4882c5745785"),
    "1.5b": ("qwen2.5-1.5b-instruct-q4_k_m.gguf", "6a1a2eb6d15622bf3c96857206351ba97e1af16c30d7a74ee38970e434e9407e"),
    "q8_0": ("smol-q8_0.gguf", "36b71033d6849a44e793bb81086fa7316d3e798c71b04456f16a8df8a231b565"),
    "q4_0": ("smol-q4_0.gguf", "11b5545342d2683712f718b9a9af398ed63469e7ee2b82a669bc691e87458a92"),
    "bf16": ("smol-bf16.gguf", "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca"),
    "f16": ("smol-f16.gguf", "563032eae383d5489cb5547f8d86ca297533cc82d02af2795bc13ad3217c561c"),
}  # fmt: skip
CELLS = {
    "p40": "prompt 40",
    "p512": "prompt 512",
    "decode": "decode 512 32",
    "p2048": "prompt 2048",
}
ALL, SHORT = tuple(CELLS), ("p40", "p512", "decode")
# Baseline, requests, rounds with fresh processes, blocks per round
GROUPS = {
    "8b-8": (("stock", ALL, 2, 5), ("ik", ALL, 2, 4)),
    "1.5b-8": (
        ("stock", ALL, 4, 5),
        ("minimal", ALL, 2, 5),
        ("ik", ALL, 2, 5),
        ("single", ("p512",), 1, 4),
    ),
    "1.5b-1": (("stock", SHORT, 2, 5),),
    **{f"{m}-8": (("stock", ALL, 4, 5),) for m in ("q8_0", "q4_0", "bf16", "f16")},
    "8b-16": (("stock", ALL, 2, 5), ("ik", ("p512", "decode"), 2, 3)),
    "1.5b-16": (("stock", ALL, 4, 5), ("minimal", ALL, 1, 5), ("ik", ALL, 1, 5)),
    **{f"{m}-16": (("stock", ALL, 4, 5),) for m in ("q8_0", "bf16")},
}
# Blocks in one round, where the round of the plan takes more than about 40 s
MOST = {"8b": 1, "1.5b-1": 3, "single": 2}
# Tries of one round in one session. With 16 threads the host may never allow one, and those groups are secondary.
TRIES = {16: 20}
PAUSE = 2  # seconds after a rejected try, so that one burst of other work does not use them up
# The groups with 16 threads leave no free core for the rest of the host. A session is complete without them.
PARTS = {
    "1": ("8b-8",),
    "2": ("1.5b-8", "1.5b-1", "q8_0-8", "q4_0-8", "bf16-8", "f16-8"),
    "3": ("8b-16", "1.5b-16", "q8_0-16", "bf16-16"),
}
# CPUs of the workers and of this script. Eight workers fill one group of cores with a common cache, and
# the script sits in the other. With 16 workers the script sleeps on a sibling. It wakes after each
# request, and its load counts against the limits.
PLACES = {1: ([3], 12), 8: (list(range(8)), 12), 16: (list(range(16)), 31)}
WAIT = 0.01  # largest part of a timed command that a worker may wait for a CPU
# The only reasons to repeat a round: the limits of trial.py, and WAIT
HOST = ("competing CPU activity", "measuring thread contention", "a worker waited")
AGAIN = 3  # exit status if the time was too short, and the same command goes on


class Round(NamedTuple):
    """Blocks of one baseline that share their processes. A block is named TURN.BLOCK as in the plan."""

    name: str
    base: str
    cells: tuple[str, ...]
    blocks: tuple[str, ...]


def schedule(group):
    """The rounds of a group in the order of the plan."""
    found = []
    for base, cells, turns, blocks in GROUPS[group]:
        keys = group, group.rsplit("-", 1)[0], base
        most = next((MOST[k] for k in keys if k in MOST), blocks)
        for turn in range(turns):
            labels = [f"{turn}.{b}" for b in range(blocks)]
            for i in range(0, blocks, most):
                part = tuple(labels[i : i + most])
                found.append(Round(f"{base}-{part[0]}", base, cells, part))
    return found


class Host(Session):
    """The limits of trial.py for workers on one, eight or sixteen cores."""

    def __init__(self, out, threads, programs, exploratory):
        cpus, controller = PLACES[threads]
        super().__init__(out, cpus[0], programs, exploratory, controller_cpu=controller)
        self.team_cpus, self.team_siblings = cpus, []
        for n in cpus:
            path = Path(f"/sys/devices/system/cpu/cpu{n}/topology/thread_siblings_list")
            (sibling,) = {int(s) for s in path.read_text().split(",")} - {n}
            self.team_siblings.append(sibling)
        self.metadata.update(team_cpus=cpus, team_siblings=self.team_siblings)
        self.save()
        self.own = time.process_time_ns()

    def load(self, delta):
        """Also the processor time of this script since the start. A limit that it breaks alone is its fault."""
        return super().load(delta) | {"own_ns": time.process_time_ns() - self.own}

    def own_share(self):
        """The largest part of a limit that this script uses alone. Above one, no repeat can help."""
        on_sibling = self.metadata["controller_cpu"] in self.team_siblings
        window, whole = (0.1, 0.05) if on_sibling else (0.7, 0.5)
        shares, before = [0.0], 0
        for w in self.metadata["windows"]:
            shares.append((w["own_ns"] - before) / w["elapsed_ns"] / window)
            before = w["own_ns"]
        if total := self.metadata.get("activity"):
            shares.append(total["own_ns"] / total["elapsed_ns"] / whole)
        return max(shares)


class Server:
    """One loaded model. It is stopped while the other arm runs."""

    def __init__(self, program, model, threads, env, session):
        self.session = session
        cpus = ",".join(map(str, PLACES[threads][0]))
        self.p = subprocess.Popen(
            ["taskset", "-c", cpus, program, "serve", model, str(threads)],
            env=os.environ | env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1,
        )  # fmt: skip
        if self.p.stdin is None or self.p.stdout is None:
            raise ValueError("no pipes")
        self.stdin, self.stdout = self.p.stdin, self.p.stdout
        if self.line() != "ready":
            raise ValueError(f"{program} did not start")
        self.p.send_signal(signal.SIGSTOP)

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.p.kill()
        self.p.wait()

    def line(self):
        return self.stdout.readline().strip()

    def ask(self, request):
        """Nanoseconds, the longest wait of a thread, and a hash of the logits."""
        self.p.send_signal(signal.SIGCONT)
        self.stdin.write(request + "\n")
        answer = self.line().split()
        self.p.send_signal(signal.SIGSTOP)
        if len(answer) != 3:
            raise ValueError(f"no answer to {request}")
        self.session.monitor()
        return int(answer[0]), int(answer[1]), answer[2]


def orders(key, turn, cells):
    """Cells of one block and which arm is first. Decode uses the cells that p512 has just filled."""
    rng = random.Random(f"{key}:{turn}")
    units = [
        ("p512", "decode") if c == "p512" and "decode" in cells else (c,)
        for c in cells
        if c != "decode"
    ]
    rng.shuffle(units)
    return [(unit, rng.random() < 0.5) for unit in units]


def agree(known, group, key, word):
    """Clean arms have one set of words for all numbers of threads, the others one per number."""
    where = group.rsplit("-", 1)[0] if ARMS[key.split()[0]][2] else group
    if known.setdefault((where, key), word) != word:
        raise ValueError(f"{group} {key}: other words than before")


def measure(session, group, item, programs, known):
    """One round. Its processes start inside the session, and each answers one request before the first block."""
    model, threads = group.rsplit("-", 1)
    arms = item.base, NEW
    rows = {c: [] for c in item.cells}
    waits, spent = dict.fromkeys(arms, 0), dict.fromkeys(arms, 0)
    words = session.metadata["words"] = {}
    with ExitStack() as stack:
        servers = {
            arm: stack.enter_context(
                Server(
                    programs[arm],
                    MODELS / FILES[model][0],
                    int(threads),
                    ARMS[arm][1],
                    session,
                )
            )
            for arm in arms
        }
        for server in servers.values():
            server.ask("prompt 512")
        for block in item.blocks:
            for unit, new_first in orders(f"{group}-{item.base}", block, item.cells):
                found = {c: {} for c in unit}
                for arm in arms[::-1] if new_first else arms:
                    for c in unit:
                        ns, wait, h = servers[arm].ask(CELLS[c])
                        agree(known, group, f"{arm} {c}", h)
                        words[f"{arm} {c}"] = h
                        waits[arm] += wait
                        spent[arm] += ns
                        if ns >= 500_000_000 and wait > WAIT * ns:
                            session.reject(
                                f"a worker waited {wait / ns:.1%} of a request: {arm} {c}"
                            )
                        found[c][arm] = ns, wait
                for c in unit:
                    rows[c].append({
                        "block": block, "first": NEW if new_first else item.base,
                        "baseline_ns": found[c][item.base][0], "candidate_ns": found[c][NEW][0],
                        "baseline_wait": found[c][item.base][1], "candidate_wait": found[c][NEW][1],
                    })  # fmt: skip
    for arm in arms:
        if waits[arm] > WAIT * spent[arm]:
            session.reject(
                f"a worker waited {waits[arm] / spent[arm]:.1%} of all requests: {arm}"
            )
    for c, data in rows.items():
        name = f"{group}-{c}-{item.base}-vs-{NEW}"
        with gzip.open(
            session.out / f"{name}.csv.gz", "wt", newline="", encoding="utf-8"
        ) as f:
            w = csv.DictWriter(f, fieldnames=data[0].keys())
            w.writeheader()
            w.writerows(data)
        session.metadata["runs"][name] = {"blocks": len(data)}
    session.finish()


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def timed(manifest):
    """SHA-256 of the program of each arm, from a manifest."""
    return {Path(k).parent.name: v["sha256"] for k, v in manifest["libraries"].items()}


def put_aside(path):
    """A try that the host rejected, or that ended with its hold"""
    folder, n = path.parent / "rejected", 0
    folder.mkdir(exist_ok=True)
    while (to := folder / f"{path.name}-{n}").exists():
        n += 1
    path.rename(to)


def attempt(target, group, item, built, known, exploratory):
    """Time one round. False if the host rejected it. Any other failure stops the driver."""
    model, threads = group.rsplit("-", 1)
    # Written before the session starts, so that this work does not count as a load of the host
    copies = BUILD / "fresh"
    shutil.rmtree(copies, ignore_errors=True)
    copies.mkdir()
    programs = {}
    for arm in (item.base, NEW):
        programs[arm] = copies / arm
        with programs[arm].open("xb") as f:
            f.write((BUILD / ARMS[arm][0] / "model").read_bytes())
            f.flush()
            os.fsync(f.fileno())
        programs[arm].chmod(0o755)
        if sha256(programs[arm]) != built[ARMS[arm][0]]:
            raise ValueError(f"the program {ARMS[arm][0]} changed")
    session = Host(
        target, int(threads), [BUILD / p / "model" for p in built], exploratory
    )
    try:
        if timed(session.metadata) != built:
            raise ValueError("the programs changed")
        session.metadata.update(
            group=group,
            round=item.name,
            blocks=list(item.blocks),
            model_sha256=FILES[model][1],
            plan=digest(repr(GROUPS[group]).encode()),
        )
        measure(session, group, item, programs, known)
        if exploratory:
            print(f"This script used {session.own_share():.0%} of a limit", flush=True)
        return True
    except Exception as error:
        busy = session.metadata["status"] == "excluded" and str(error).startswith(HOST)
        if busy and session.own_share() <= 1:
            print(
                f"{group} {item.name}: rejected, {str(error).split(':')[0]}. "
                f"This script used {session.own_share():.0%} of a limit",
                flush=True,
            )
            time.sleep(PAUSE)
            return False
        why = f"this script broke a limit itself: {error}" if busy else str(error)
        session.metadata.update(status="failed", reason=why)
        session.save()
        raise ValueError(f"{target}: {why}") from error
    finally:
        shutil.rmtree(copies, ignore_errors=True)


def finished(out, group):
    """The manifests of the complete rounds by name, or of the complete group under an empty name."""
    names = [r.name for r in schedule(group)]
    if (out / group / "manifest.json").exists():
        names = [""]
    found = {}
    for name in names:
        path = out / group / name
        if not path.exists():
            continue
        manifest = path / "manifest.json"
        m = json.loads(manifest.read_bytes()) if manifest.exists() else {}
        status = m.get("status", "incomplete")
        if name and status in ("incomplete", "excluded"):
            put_aside(path)
        elif status != "complete":
            raise ValueError(f"{path} is {status}. Find out why and move it away")
        else:
            found[name] = m
    return found


def run(out, groups, seconds, exploratory):
    """Run the missing rounds in the order of the plan, and name each group that still lacks one."""
    end, longest = time.monotonic() + seconds, 0.0
    revision = command("jj", "log", "-r", "@-", "--no-graph", "-T", "commit_id")
    built = {p: sha256(BUILD / p / "model") for p in ("stock", NEW, "minimal", "ik")}
    # What is there already fixes the words, the programs and the revision of the rest.
    known, checked = {}, set()
    done = {group: finished(out, group) for group in GROUPS}
    for group, found in done.items():
        for name, m in found.items():
            if timed(m) != built:
                raise ValueError(f"{group} {name} timed other programs")
            if name and m["revision"] != revision:
                raise ValueError(f"{group} {name} is from revision {m['revision']}")
            for key, word in m["words"].items():
                agree(known, group, key, word)
    late, given_up = [], []
    for group in groups:
        model, threads = group.rsplit("-", 1)
        most = TRIES.get(int(threads))
        for item in schedule(group):
            if "" in done[group] or item.name in done[group]:
                continue
            if model not in checked:
                name, want = FILES[model]
                if (got := sha256(MODELS / name)) != want:
                    raise ValueError(f"{name}: {got}")
                checked.add(model)
            target = out / group / item.name
            tried = len(list((out / group / "rejected").glob(f"{item.name}-*")))
            while True:
                if most and tried >= most:
                    given_up.append(group)
                    break
                if time.monotonic() + longest > end:
                    late.append(group)
                    break
                begin = time.monotonic()
                good = attempt(target, group, item, built, known, exploratory)
                longest = max(longest, time.monotonic() - begin)
                if good:
                    break
                put_aside(target)
                tried += 1
            if group in late + given_up:
                break
        else:
            print(f"{group}: complete", flush=True)
    return late, given_up


def rejected(out):
    """Every try that does not count, of whole groups and of rounds, with its reason."""
    found = []
    for group in GROUPS:
        whole = out.glob(f"{group}.rejected*")
        parts = (out / group / "rejected").glob("*")
        for path in sorted([*whole, *parts]):
            manifest = path / "manifest.json"
            m = json.loads(manifest.read_bytes()) if manifest.exists() else {}
            name = path.name.rsplit("-", 1)[0] if path.parent.name == "rejected" else ""
            found.append(
                {"group": group, "round": name, "reason": m.get("reason", "cut off")}
            )
    return found


def rehearse(groups, tries=5):
    """The first block of every baseline as a real round, with all limits. Leaves nothing behind."""
    out, failed = BUILD / "rehearsal", []
    built = {p: sha256(BUILD / p / "model") for p in ("stock", NEW, "minimal", "ik")}
    known = {}
    for group in groups:
        for item in schedule(group):
            if item.blocks[0] != "0.0":
                continue
            for _ in range(tries):
                shutil.rmtree(out, ignore_errors=True)
                one = item._replace(blocks=item.blocks[:1])
                if attempt(out, group, one, built, known, True):
                    print(f"{group} {item.base}: words and limits kept", flush=True)
                    break
            else:
                failed.append(f"{group} {item.base}")
    shutil.rmtree(out, ignore_errors=True)
    return failed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("groups", nargs="*", metavar="GROUP", help=" ".join(GROUPS))
    p.add_argument("--part", choices=PARTS, help="1 and 2: 8 threads and 1. 3: 16")
    p.add_argument("--check", action="store_true", help="rehearse, with all limits")
    p.add_argument("--out", type=Path, help="the directory of one session")
    p.add_argument("--seconds", type=float, default=600, help="start no round that may end later")  # fmt: skip
    p.add_argument("--exploratory", action="store_true", help="also in a changed tree")
    a = p.parse_args()
    if a.check == bool(a.out):
        p.error("use --check or --out")
    if a.part and a.groups:
        p.error("use --part or name the groups")
    groups = a.groups or PARTS.get(a.part, tuple(GROUPS))
    if unknown := set(groups) - set(GROUPS):
        p.error(f"no such group: {' '.join(sorted(unknown))}")
    if a.check:
        if failed := rehearse(groups):
            raise SystemExit(f"never within the limits: {', '.join(failed)}")
        return
    late, given_up = run(a.out, groups, a.seconds, a.exploratory)
    print(f"{len(rejected(a.out))} tries rejected so far in this session")
    for group in given_up:
        print(f"{group}: a round used all its tries, so the group is not measured")
    if late:
        print(f"run the same command again for {' '.join(late)}")
        sys.exit(AGAIN)


if __name__ == "__main__":
    main()
