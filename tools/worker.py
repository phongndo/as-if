#!/usr/bin/env python3
"""Prepare, inspect, run, and clean up isolated jj worker workspaces."""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

MODEL = "opencode-go/deepseek-v4.1-flash-fast"
ROOT = Path(__file__).resolve().parents[1]
WORK = Path.home() / "code" / "worktrees"
META_REL = Path(".local") / "worker-meta.json"

# Shared registries and root manifests belong to the lead workspace only.
PROTECTED_PATHS = frozenset(
    {
        "AGENTS.md",
        "AsIf.lean",
        "Makefile",
        "ROADMAP.md",
        "benchmarks/archives.sha256",
        "benchmarks/suites.txt",
        "benchmarks/tests.txt",
        "docs/claim-coverage.md",
        "docs/claim-register.md",
        "tests/Audit.lean",
        "tools/ci-targets.txt",
        "tools/ci.py",
        "tools/ci_receipts.py",
        "tools/evidence_readers.py",
        "tools/claims.sha256",
        "tools/evidence.sha256",
    }
)


def output(*args: str, cwd: Path = ROOT) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def worker_name(name: str) -> str:
    if not re.fullmatch(r"[a-z][a-z0-9-]{0,47}", name) or name == "default":
        raise argparse.ArgumentTypeError(
            "use a short lowercase worker name, e.g. edges-a"
        )
    return name


def current_workspace(cwd: Path = ROOT) -> str:
    return output(
        "jj", "workspace", "list", "-T", "if(current_workspace, name)", cwd=cwd
    )


def ensure_not_worker(root: Path = ROOT, work_dir: Path = WORK) -> None:
    try:
        root.resolve().relative_to(work_dir.resolve())
    except ValueError:
        return
    raise SystemExit("refusing to manage worker workspaces from inside a worker")


def normalize_prefix(path: str) -> str:
    cleaned = path.strip().strip("/")
    if not cleaned or ".." in Path(cleaned).parts:
        raise argparse.ArgumentTypeError(f"invalid --allow prefix: {path!r}")
    return cleaned


def check_policy(
    changed_paths: list[str],
    *,
    allow: list[str] | tuple[str, ...] = (),
    protected: frozenset[str] = PROTECTED_PATHS,
) -> list[str]:
    """Return policy violation messages for changed repository-relative paths."""
    violations: list[str] = []
    prefixes = [normalize_prefix(p) for p in allow]
    for raw in sorted(set(changed_paths)):
        rel = raw.strip().lstrip("./")
        if rel in protected:
            violations.append(f"lead-owned shared file modified: {rel}")
        if prefixes and not any(
            rel == prefix or rel.startswith(prefix + "/") for prefix in prefixes
        ):
            violations.append(f"path outside allowed prefixes {prefixes}: {rel}")
    return violations


def _registered_dest(name: str, *, cwd: Path = ROOT, work_dir: Path = WORK) -> Path:
    dest = work_dir / name
    recorded = Path(output("jj", "workspace", "root", "--name", name, cwd=cwd))
    if (
        dest.is_symlink()
        or not dest.is_dir()
        or not dest.samefile(recorded)
        or dest.samefile(cwd)
    ):
        raise SystemExit("worker path differs from the registered jj workspace")
    current = current_workspace(dest)
    if current != name or not (dest / "lean-toolchain").is_file():
        raise SystemExit(f"expected an as-if workspace named {name}")
    return dest


def _read_meta(dest: Path) -> dict[str, Any]:
    path = dest / META_REL
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding="utf-8"))


def _changed_files(dest: Path, base: str | None) -> list[str]:
    args = ["jj", "diff", "--name-only"]
    if base:
        args.extend(["--from", base, "--to", "@"])
    text = output(*args, cwd=dest)
    return [line for line in text.splitlines() if line.strip()]


def _scratch_entries(dest: Path) -> list[str]:
    found: list[str] = []
    for sub in (".local", "build"):
        root = dest / sub
        if not root.exists():
            continue
        for item in sorted(root.rglob("*")):
            if item.is_file() and item.relative_to(dest) != META_REL:
                found.append(str(item.relative_to(dest)))
    return found


def check() -> None:
    for name in ("jj", "opencode"):
        if not shutil.which(name):
            raise SystemExit(f"{name} missing from PATH")
        print(output(name, "--version"))
    models = output("opencode", "--standalone", "models").splitlines()
    if MODEL not in models:
        raise SystemExit(
            f"{MODEL} is unavailable; check the provider before assigning tasks"
        )
    print(f"Listed: {MODEL}. No inference or billing test performed.")


def prepare(
    name: str,
    base: str,
    allow: list[str] | None = None,
    *,
    cwd: Path = ROOT,
    work_dir: Path = WORK,
) -> Path:
    ensure_not_worker(cwd, work_dir)
    revision = output("jj", "log", "--no-graph", "-r", base, "-T", "commit_id", cwd=cwd)
    if not re.fullmatch(r"[0-9a-f]{40}", revision) or not revision.strip("0"):
        raise SystemExit("base must select one non-root revision")
    work_dir.mkdir(parents=True, exist_ok=True)
    dest = work_dir / name
    if dest.exists() or dest.is_symlink():
        raise SystemExit(f"refusing to reuse {dest}")
    subprocess.run(
        [
            "jj",
            "workspace",
            "add",
            "--colocate",
            "--name",
            name,
            "-r",
            revision,
            str(dest),
        ],
        cwd=cwd,
        check=True,
    )
    meta_path = dest / META_REL
    meta_path.parent.mkdir(parents=True, exist_ok=True)
    meta = {
        "name": name,
        "base": revision,
        "creator": current_workspace(cwd),
        "allow": [normalize_prefix(p) for p in (allow or [])],
        "utc_created": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(f"{name}: {dest} based on {revision}")
    return dest


def list_workers(*, cwd: Path = ROOT, work_dir: Path = WORK) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    if not work_dir.is_dir():
        return rows
    for entry in sorted(work_dir.iterdir()):
        if entry.is_symlink() or not entry.is_dir():
            continue
        meta = _read_meta(entry)
        try:
            change = output(
                "jj",
                "log",
                "--no-graph",
                "-r",
                "@",
                "-T",
                "change_id.short()",
                cwd=entry,
            )
            changed = _changed_files(entry, meta.get("base"))
        except subprocess.CalledProcessError:
            change = "unregistered"
            changed = []
        rows.append(
            {
                "name": entry.name,
                "path": str(entry),
                "creator": meta.get("creator", ""),
                "base": str(meta.get("base", ""))[:12],
                "change": change,
                "changed": len(changed),
            }
        )
    return rows


def inspect_worker(
    name: str,
    *,
    cwd: Path = ROOT,
    work_dir: Path = WORK,
) -> dict[str, Any]:
    dest = _registered_dest(name, cwd=cwd, work_dir=work_dir)
    meta = _read_meta(dest)
    base = meta.get("base")
    changed = _changed_files(dest, base)
    violations = check_policy(changed, allow=meta.get("allow", []))
    scratch = _scratch_entries(dest)
    return {
        "name": name,
        "path": str(dest),
        "base": base,
        "creator": meta.get("creator", ""),
        "allow": meta.get("allow", []),
        "changed": changed,
        "scratch": scratch,
        "violations": violations,
    }


def remove_worker(
    name: str,
    *,
    force: bool = False,
    cwd: Path = ROOT,
    work_dir: Path = WORK,
) -> None:
    ensure_not_worker(cwd, work_dir)
    dest = _registered_dest(name, cwd=cwd, work_dir=work_dir)
    meta = _read_meta(dest)
    caller = current_workspace(cwd)
    creator = meta.get("creator")
    if creator and creator != caller and not force:
        raise SystemExit(
            f"workspace {name} was created by {creator!r}, not {caller!r}; pass --force to override"
        )
    changed = _changed_files(dest, meta.get("base"))
    scratch = _scratch_entries(dest)
    if (changed or scratch) and not force:
        raise SystemExit(
            f"refusing to delete {name} with unaccounted files "
            f"(changed={len(changed)}, scratch={len(scratch)}); inspect first or pass --force"
        )
    subprocess.run(["jj", "workspace", "forget", name], cwd=cwd, check=True)
    shutil.rmtree(dest)
    print(f"removed {name}: {dest}")


def run(name: str, dry_run: bool) -> None:
    ensure_not_worker()
    dest = _registered_dest(name)
    if dry_run:
        print(f"Ready: {dest} → {MODEL}. No model contacted.")
        return
    if sys.stdin.isatty():
        raise SystemExit("pipe one scoped task on stdin")
    task = sys.stdin.read().strip()
    if not task or len(task.encode()) > 24000:
        raise SystemExit("expected 1–24000 bytes of instructions")
    prompt = (
        f"You are as-if leaf worker {name}. Read AGENTS.md. Work only in this jj workspace. "
        "Do not spawn agents, edit shared repositories, push, change bookmarks, or publish. "
        "Leave any assigned changes in @ for the lead to review. Report changed paths, "
        "checks actually run, uncertainties and a concrete way to falsify your result.\n\n"
        + task
    )
    env = dict(
        os.environ,
        LEAN_NUM_THREADS="1",
        CMAKE_BUILD_PARALLEL_LEVEL="1",
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
    )
    subprocess.run(
        [
            "opencode",
            "--standalone",
            "run",
            "--model",
            MODEL,
            "--title",
            f"as-if: {name}",
            prompt,
        ],
        cwd=dest,
        env=env,
        stdin=subprocess.DEVNULL,
        check=True,
    )


def main(argv: list[str] | None = None) -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    commands.add_parser("check", help="check CLI availability without sending a prompt")
    commands.add_parser(
        "list", help="list worker workspaces under the worker directory"
    )

    add = commands.add_parser("prepare", help="create a fresh workspace; no inference")
    add.add_argument("name", type=worker_name)
    add.add_argument(
        "--base", default="@-", help="jj revision; defaults to the lead's parent"
    )
    add.add_argument(
        "--allow",
        action="append",
        default=[],
        type=normalize_prefix,
        help="restrict inspected edits to these repo-relative path prefixes (repeatable)",
    )

    show = commands.add_parser("path", help="print the path of a registered worker")
    show.add_argument("name", type=worker_name)

    insp = commands.add_parser(
        "inspect", help="review changed files, scratch files, and shared-file policy"
    )
    insp.add_argument("name", type=worker_name)

    rm = commands.add_parser(
        "remove", help="forget and delete a worker workspace after accounting for edits"
    )
    rm.add_argument("name", type=worker_name)
    rm.add_argument(
        "--force",
        action="store_true",
        help="delete even with unaccounted changes, scratch files, or different creator",
    )

    launch = commands.add_parser(
        "run", help="send the task on stdin to one DeepSeek worker"
    )
    launch.add_argument("name", type=worker_name)
    launch.add_argument("--dry-run", action="store_true")

    args = cli.parse_args(argv)
    if args.command == "check":
        check()
    elif args.command == "list":
        print(json.dumps(list_workers(), indent=2))
    elif args.command == "prepare":
        prepare(args.name, args.base, args.allow)
    elif args.command == "path":
        print(_registered_dest(args.name))
    elif args.command == "inspect":
        report = inspect_worker(args.name)
        print(json.dumps(report, indent=2))
        if report["violations"]:
            return 1
    elif args.command == "remove":
        remove_worker(args.name, force=args.force)
    else:
        run(args.name, args.dry_run)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
