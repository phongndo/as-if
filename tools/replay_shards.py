#!/usr/bin/env python3
"""Replay every Lean module of AsIf with leanchecker, partitioned into shards.

Each shard I/N checks every Nth module in sorted order (round-robin, so heavy
kernel-sweep modules spread evenly across shards). Running shards 1/N..N/N
replays every declaration in AsIf.lean and AsIf/**/*.lean.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import lean_build


def discover_modules(root: Path = ROOT) -> list[str]:
    """Return every Lean module name under AsIf/ plus the root AsIf module."""
    root_file = root / "AsIf.lean"
    asif_dir = root / "AsIf"
    if not root_file.is_file() or not asif_dir.is_dir():
        raise ValueError(f"missing AsIf.lean or AsIf/ under {root}")
    modules = ["AsIf"]
    for path in sorted(asif_dir.rglob("*.lean")):
        rel = path.relative_to(root).with_suffix("")
        modules.append(".".join(rel.parts))
    return sorted(modules)


def select_shard(modules: list[str], choice: str) -> list[str]:
    """Return the I-th of N round-robin shards (1-indexed)."""
    match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", choice)
    if not match:
        raise ValueError(f"bad replay shard {choice!r}")
    index, total = int(match[1]), int(match[2])
    if index > total or total > len(modules):
        raise ValueError(f"bad replay shard {choice!r} for {len(modules)} modules")
    return sorted(modules)[index - 1 :: total]


def _replay_one(checker: str, module: str, cwd: Path) -> tuple[str, int, str]:
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    proc = subprocess.run(
        ["lake", "env", checker, module],
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    return module, proc.returncode, proc.stdout


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--shard",
        default="1/1",
        help="shard to replay, formatted as I/N (default 1/1)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="parallel leanchecker processes (default: RAM-aware budget)",
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="print the selected modules and exit without running leanchecker",
    )
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)

    modules = discover_modules(ROOT)
    selected = select_shard(modules, args.shard)
    if args.list:
        for mod in selected:
            print(mod)
        return 0

    if args.jobs is not None:
        if args.jobs < 1:
            raise ValueError("--jobs must be >= 1")
        jobs = args.jobs
    else:
        total_gib, avail_gib = lean_build.host_memory_gib()
        jobs = lean_build.choose_threads(total_gib, avail_gib, os.cpu_count())

    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True
    ).strip()
    checker = str(Path(prefix) / "bin" / "leanchecker")

    failures: list[tuple[str, int, str]] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for mod, rc, out in pool.map(lambda m: _replay_one(checker, m, ROOT), selected):
            if rc != 0:
                failures.append((mod, rc, out))
                print(f"FAIL replay {mod} (rc={rc}):\n{out[-1200:]}", flush=True)

    if failures:
        names = ", ".join(m for m, _, _ in failures[:10])
        print(
            f"replayed {len(selected)}/{len(modules)} modules of AsIf "
            f"(shard {args.shard}, {len(failures)} failed: {names})",
            file=sys.stderr,
            flush=True,
        )
        return 1

    print(
        f"replayed {len(selected)}/{len(modules)} modules of AsIf "
        f"(shard {args.shard}, 0 failed)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
