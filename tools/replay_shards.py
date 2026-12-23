#!/usr/bin/env python3
"""Replay the Lean modules of AsIf with leanchecker, all at once or in parts.

A few hundred modules, most of them kernel computations, take nearly all of the
time. A shard I/N builds and replays its part of them and of the light modules
that import none, so no shard builds the whole library. `rest` replays the light
modules that import heavy ones, after a complete build. The shards 1/N to N/N and
`rest` together replay every declaration in AsIf.lean and AsIf/**/*.lean, and
`all` does it in one run.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from collections import Counter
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


# Only the balance of the shards depends on these. A heavy module costs as much as
# forty light ones.
SERIES = (
    "Cases|Cells|Down|Edges|High|Hits|Lanes?|Low|Near|Parts|Points|Polar|Rights|Ring[NP]"
    "|Runs|Sides|SinfB|Skips|Strips?|Sweep|Trig[BP]|Up|Walks"
)
HEAVY = re.compile(rf"(?:{SERIES})\d+[A-Z]?$|(?:Cases|Cells|Low)$")
COST = 40


def unknown_series(modules: list[str], least: int = 4) -> list[str]:
    """Return the numbered series that `HEAVY` does not know.

    Their modules would count as light. The parts would be unequal, and the last job
    would replay every module that imports one of them.
    """
    parts = (re.fullmatch(r"(.*?)\d+[A-Z]?", m) for m in modules)
    stems = Counter(p[1] for p in parts if p)
    return sorted(
        s for s, n in stems.items() if n >= least and not HEAVY.search(s + "1")
    )


def read_closures(modules: list[str], root: Path = ROOT) -> dict[str, set[str]]:
    """Map each module to itself and all modules of AsIf that it imports."""
    known = set(modules)
    closures: dict[str, set[str]] = {}

    def visit(module: str) -> set[str]:
        if module not in closures:
            path = root / (module.replace(".", "/") + ".lean")
            text = path.read_text(encoding="utf-8")
            closures[module] = {module}
            for name in re.findall(r"^import (\S+)", text, re.MULTILINE):
                if name in known:
                    closures[module] |= visit(name)
        return closures[module]

    for module in modules:
        visit(module)
    return closures


def split(closures: dict[str, set[str]], total: int) -> tuple[list[str], ...]:
    """Return `total` shards and the rest: light modules that import heavy ones.

    Each module goes to the shard that then has the least to build and replay.
    """
    heavy = {m: sum(1 for i in c if HEAVY.search(i)) for m, c in closures.items()}

    def cost(modules: set[str]) -> int:
        return sum(COST if HEAVY.search(m) else 1 for m in modules)

    parts: list[list[str]] = [[] for _ in range(total)]
    built: list[set[str]] = [set() for _ in range(total)]
    load = [0] * total
    rest = [m for m in sorted(closures) if heavy[m] and not HEAVY.search(m)]
    for module in sorted(set(closures) - set(rest), key=lambda m: (-heavy[m], m)):
        after = [load[i] + cost(closures[module] - built[i]) for i in range(total)]
        best = after.index(min(after))
        parts[best].append(module)
        built[best] |= closures[module]
        load[best] = after[best] + cost({module})
    return (*parts, rest)


def select_shard(closures: dict[str, set[str]], choice: str) -> list[str]:
    """Return the modules of `all`, `rest` or the I-th of N shards (1-indexed)."""
    if choice == "all":
        return sorted(closures)
    if choice == "rest":
        return split(closures, 1)[-1]
    match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", choice)
    if not match:
        raise ValueError(f"bad replay shard {choice!r}")
    index, total = int(match[1]), int(match[2])
    if index > total or total > len(closures):
        raise ValueError(f"bad replay shard {choice!r} for {len(closures)} modules")
    return split(closures, total)[index - 1]


def drop_import_lists(
    selected: list[str], modules: list[str], root: Path = ROOT
) -> list[str]:
    """Drop the modules whose name leanchecker takes for all modules below it.

    `leanchecker AsIf` replays the whole library again. A file with such a name may
    hold only imports. Then it declares nothing, and nothing is left to replay.
    """
    alone = []
    for module in selected:
        if not any(other.startswith(module + ".") for other in modules):
            alone.append(module)
            continue
        text = (root / (module.replace(".", "/") + ".lean")).read_text("utf-8")
        if not re.fullmatch(r"(?:import AsIf(?:\.\w+)+\n)+", text):
            raise ValueError(f"{module} is a prefix and holds more than imports")
    return alone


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
        default="all",
        help="I/N, rest or all (default)",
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
        help="print the selected modules and exit without building or replaying",
    )
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)

    modules = discover_modules(ROOT)
    selected = select_shard(read_closures(modules), args.shard)
    replayed = drop_import_lists(selected, modules)
    if args.list:
        for mod in selected:
            print(mod)
        return 0

    # `make replay` builds the whole library first, but not for one shard.
    if "/" in args.shard and (status := lean_build.main(selected)):
        return status

    if args.jobs is not None:
        if args.jobs < 1:
            raise ValueError("--jobs must be >= 1")
        jobs = args.jobs
    else:
        total_gib, avail_gib = lean_build.host_memory_gib()
        jobs = lean_build.choose_threads(
            total_gib,
            avail_gib,
            os.cpu_count(),
            override=lean_build.env_int("LEAN_BUILD_THREADS"),
        )

    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True
    ).strip()
    checker = str(Path(prefix) / "bin" / "leanchecker")

    failures: list[tuple[str, int, str]] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for mod, rc, out in pool.map(lambda m: _replay_one(checker, m, ROOT), replayed):
            if rc != 0:
                failures.append((mod, rc, out))
                print(f"FAIL replay {mod} (rc={rc}):\n{out[-1200:]}", flush=True)

    if failures:
        names = ", ".join(m for m, _, _ in failures[:10])
        print(
            f"replayed {len(replayed)}/{len(modules)} modules of AsIf "
            f"(shard {args.shard}, {len(failures)} failed: {names})",
            file=sys.stderr,
            flush=True,
        )
        return 1

    print(
        f"replayed {len(replayed)}/{len(modules)} modules of AsIf "
        f"(shard {args.shard}, 0 failed)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
