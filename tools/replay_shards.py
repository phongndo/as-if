#!/usr/bin/env python3
"""Replay the Lean modules of AsIf with leanchecker, all at once or in parts.

A few hundred modules, most of them kernel computations, take nearly all of the
time. A shard I/N builds and replays its part of them and of the light modules
that import none, so no shard builds the whole library. `rest` replays the light
modules that import heavy ones, after a complete build. The shards 1/N to N/N and
`rest` together replay every declaration in AsIf.lean and AsIf/**/*.lean, and
`all` does it in one run. After building AsIf.Observations, use
`--observations` to replay its full local import closure.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import batched
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import lean_build
from tools.lean_sources import discover_modules, read_closures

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


def require_root(closures: dict[str, set[str]], package: str):
    """Catch a detached proof before spending a CI build on its shard."""
    missing = sorted(closures.keys() - closures[package])
    if missing:
        raise ValueError(f"{package} does not import {', '.join(missing)}")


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
    prefixes = set()
    for module in modules:
        while "." in module:
            module = module.rsplit(".", 1)[0]
            prefixes.add(module)
    alone = []
    for module in selected:
        if module not in prefixes:
            alone.append(module)
            continue
        text = (root / (module.replace(".", "/") + ".lean")).read_text("utf-8")
        package = re.escape(module.partition(".")[0])
        if not re.fullmatch(rf"(?:import {package}(?:\.\w+)+\n)+", text):
            raise ValueError(f"{module} is a prefix and holds more than imports")
    return alone


def replay_batch(checker: str, modules, cwd: Path, env) -> tuple[int, str]:
    """A zero exit alone says nothing about which modules ran.

    leanchecker treats names as prefixes and can report modules in reverse
    order. Ask for exact leaf names, then match the whole reported multiset.
    """
    if not modules or len(set(modules)) != len(modules):
        raise ValueError("empty replay or duplicate requested module")
    proc = subprocess.run(
        ["lake", "env", checker, "--verbose", *modules],
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    # The pinned checker emits only these lines on success. Filtering by
    # prefix would silently discard a conflicting diagnostic on stderr.
    reported = Counter(proc.stdout.splitlines())
    expected = Counter(f"replaying {name}" for name in modules)
    if proc.returncode == 0 and reported != expected:
        return (
            1,
            f"unexpected Lean replay, missing {expected - reported}, extra {reported - expected}",
        )
    return proc.returncode, proc.stdout


def _replay_one(checker: str, module: str, cwd: Path) -> tuple[str, int, str]:
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    return module, *replay_batch(checker, [module], cwd, env)


def real_modules(root: Path = ROOT / "real") -> list[str]:
    modules = discover_modules(root, "AsIfReal")
    require_root(read_closures(modules, root), "AsIfReal")
    return drop_import_lists(modules, modules, root)


def real_receipt(checked: list[str]) -> str:
    digest = hashlib.sha256("\n".join(checked).encode()).hexdigest()
    return f"replayed {len(checked)} modules of AsIfReal sha256={digest}"


def observation_plan(root: Path = ROOT, *, check_build=False) -> tuple[list[str], str]:
    """Exact checker arguments and expected receipt for the tutorial.

    Bind both the replayed names and any import-only prefixes. The source
    plan is available before building, but replay must also match Lake.
    """
    modules = discover_modules(root)
    closures = read_closures(modules, root)
    entry = "AsIf.Observations"
    selected = sorted(closures.get(entry, ()))
    if len(selected) < 2:
        raise ValueError(f"missing {entry} or empty project imports")
    if check_build:
        from tools import lean_artifacts

        # The hosted proof job can reuse setup files from another runner.
        lean_artifacts.check_imports(root / lean_artifacts.BUILD, selected, closures)
    checked = drop_import_lists(selected, modules, root)
    names = set(checked)
    manifest = "".join(
        f"{'replay' if name in names else 'imports'} {name}\n" for name in selected
    )
    digest = hashlib.sha256(manifest.encode()).hexdigest()
    return (
        checked,
        f"replayed {len(checked)}/{len(selected)} modules of {entry} sha256={digest}",
    )


def shard_receipt(names: list[str], total: int, part: str) -> str:
    """Bind the successful replay to the full list of exact module names."""
    if not names or len(set(names)) != len(names):
        raise ValueError("no completed replays or duplicate module name")
    sha = hashlib.sha256("".join(f"{name}\n" for name in names).encode()).hexdigest()
    return f"replayed {len(names)}/{total} modules of AsIf (shard {part}, 0 failed) sha256={sha}"


def checker_path(root: Path) -> str:
    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=root, text=True
    ).strip()
    return str(Path(prefix) / "bin" / "leanchecker")


def batch_environment() -> dict[str, str]:
    """An earlier Lake invocation may have run with a different budget."""
    threads = lean_build.env_int("LEAN_NUM_THREADS") or 2
    _, available = lean_build.host_memory_gib()
    limit = lean_build.at_launch(threads, available)
    return dict(os.environ, LEAN_NUM_THREADS=str(limit))


def replay_real(root: Path) -> int:
    """Amortize startup and check each batch before admitting the next."""
    checker = checker_path(root)
    modules = real_modules(root)
    if not modules:
        raise ValueError("no real-function modules")
    checked = []
    for group in batched(modules, 64):
        env = batch_environment()
        print(f"Real checker threads: {env['LEAN_NUM_THREADS']}", flush=True)
        code, output = replay_batch(checker, group, root, env)
        if code:
            print(
                f"failed replay {group[0]} through {group[-1]}\n{output[-2400:]}",
                file=sys.stderr,
            )
            return code
        checked.extend(group)
        print(
            f"Real replay {len(checked)}/{len(modules)} through {group[-1]}", flush=True
        )
    print(real_receipt(checked))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--real", action="store_true", help="replay the Mathlib project")
    mode.add_argument(
        "--observations",
        action="store_true",
        help="replay AsIf.Observations and its local imports after a build",
    )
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

    if (args.real or args.observations) and (
        args.shard != "all" or args.jobs is not None or os.getenv("ASIF_REPLAY_STAGE")
    ):
        option = "--real" if args.real else "--observations"
        parser.error(f"{option} cannot be sharded or staged")

    if args.real:
        if args.list:
            print(*real_modules(), sep="\n")
            return 0
        return replay_real(ROOT / "real")

    if args.observations:
        checked, receipt = observation_plan(ROOT, check_build=not args.list)
        if args.list:
            print(*checked, sep="\n")
            return 0
        code, output = replay_batch(
            checker_path(ROOT), checked, ROOT, batch_environment()
        )
        if code:
            print(f"failed replay AsIf.Observations\n{output}", file=sys.stderr)
            return code
        print(receipt)
        return 0

    modules = discover_modules(ROOT)
    closures = read_closures(modules, ROOT)
    require_root(closures, "AsIf")
    selected = select_shard(closures, args.shard)
    replayed = drop_import_lists(selected, modules, ROOT)
    if args.list:
        for mod in selected:
            print(mod)
        return 0

    # Bind the source bytes before Lake starts. The import graph alone
    # would miss a change to a definition during the build or replay.
    destination = os.environ.get("ASIF_REPLAY_STAGE")
    if destination:
        from tools import lean_artifacts

        if "/" not in args.shard:
            parser.error("ASIF_REPLAY_STAGE requires a numbered shard")
        before_sources = lean_artifacts.source_digest(ROOT, modules)

    # `make replay` builds the whole library first, but not for one shard.
    if "/" in args.shard and (status := lean_build.main(selected)):
        return status

    checker = checker_path(ROOT)

    # Capture the object identities before launching any kernel checker.
    if destination:
        inputs = sorted(set().union(*(closures[name] for name in selected)))
        build = ROOT / lean_artifacts.BUILD
        lean_artifacts.check_imports(build, inputs, closures, local=True)
        before = lean_artifacts.objects(build, inputs)
    # Re-evaluate resources after Lake and the import checks. The job's
    # initial allocation can no longer describe the available memory.
    if args.jobs is not None and args.jobs < 1:
        raise ValueError("--jobs must be >= 1")
    total, available = lean_build.host_memory_gib()
    jobs = lean_build.choose_threads(
        total,
        available,
        os.cpu_count(),
        override=args.jobs or lean_build.env_int("LEAN_BUILD_THREADS"),
    )
    jobs = lean_build.at_launch(jobs, available)
    print(f"Lean replay workers: {jobs}", flush=True)
    completed = []
    failures: list[tuple[str, int, str]] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for mod, rc, out in pool.map(lambda m: _replay_one(checker, m, ROOT), replayed):
            if rc != 0:
                failures.append((mod, rc, out))
                print(f"FAIL replay {mod} (rc={rc}):\n{out[-1200:]}", flush=True)
            else:
                completed.append(mod)

    if failures:
        names = ", ".join(m for m, _, _ in failures[:10])
        print(
            f"replayed {len(replayed)}/{len(modules)} modules of AsIf "
            f"(shard {args.shard}, {len(failures)} failed: {names})",
            file=sys.stderr,
            flush=True,
        )
        return 1

    if completed != replayed:
        raise ValueError("missing, reordered or unexpected Lean checker result")
    if destination:
        lean_artifacts.stage(
            ROOT,
            args.shard,
            Path(destination),
            completed,
            before,
            before_sources=before_sources,
        )

    print(shard_receipt(completed, len(modules), args.shard), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
