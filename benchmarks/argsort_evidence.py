"""Replay the sessions and the decisions of argsort-plan.md. See docs/stable-argsort.md."""

import argparse
import re
import statistics
from collections import defaultdict
from pathlib import Path

from argsort import (
    CONTROLS,
    FILES,
    KEPT,
    LAYOUTS,
    LIBRARIES,
    MEMORY,
    NEARLY,
    NEW,
    PARTS,
    SEEDS,
    SOURCES,
    SUITES,
    WORKER,
    baselines,
    plan,
    settled,
)
from parts import load_parts
from record import require
from trial import digest, wait_ok

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "TODO"  # set by the lead when both sessions are archived
PRIMARY = [
    "argsort-f8-100000",
    "argsort-f8-1000000",
    "argsort-i8-1000000",
    "lexsort-2-1000000",
    "frame-group-x-100000",
    "frame-group-x-1000000",
    "sum-duplicates-1000000",
    "bytes-random-100000",
    "image-sort-rows",
]
CELLS = len(LAYOUTS) * len(SEEDS)  # of a comparison in one session
ROWS = 200_000  # elements in all rows of a call, SMALL in the worker
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
KEY = re.compile(r"(bench-argsort(?:-alt)?)-(.+)-(\w+)-vs-radix-s(\d+)")


def split(key):
    """Invert the driver's run name: label, call, baseline, seed."""
    found = KEY.fullmatch(key)
    if found is None:
        raise ValueError(f"unknown run {key}")
    label, name, base, seed = found.groups()
    return label, name, base, int(seed)


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for alt, calls in todo:
        for seed in SEEDS:
            for name in calls:
                for base in baselines(name):
                    yield f"bench-argsort{alt}", name, base, seed


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def floor(name):
    return 0.70 if name in NEARLY else 0.85 if name in NEW else 0.95


def judge(name, base, rows):
    """The plan's word for a comparison. Its cells come by session, layout and seed."""
    if base != "stock" or name in CONTROLS:
        return ""  # another library, another kind of sort or a control: decides nothing
    gains = [r["median_speedup"] for r in rows]
    limit = floor(name)
    lost = [g < limit for g in gains]
    if any(sum(lost[i : i + CELLS]) >= 2 for i in range(0, len(lost), CELLS)):
        return "BLOCKS"
    if name in KEPT + NEW and statistics.median(gains) < limit:
        return "BLOCKS"
    return "accident" if any(lost) else ""


def sessions(suite):
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"argsort-{suite}-{cpu}.tar.gz")
        yield cpu, parts, len(excluded)


def memory(m):
    """The workers kept their memory, but got new memory where the plan asks for it."""
    require(m.get("memory") == MEMORY, "limits of the allocator")
    for key, s in m["runs"].items():
        _, name, base, _ = split(key)
        require(
            list(s["faults"]) == [base, "radix"]
            and all(len(blocks) == 30 for blocks in s["faults"].values()),
            f"{key}: page faults of each block",
        )
        require(settled(name, s["faults"]), f"{key}: too many or too few page faults")


def read(suite, found, revision):
    """The build and the cells of each comparison."""
    outputs, builds, cells = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS[suite], f"{suite}: parts")
        libraries, others = {}, []
        for part, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            require(wait_ok(m["workers"]), "the workers waited for the CPU")
            runs = [split(key) for key in m["runs"]]
            require(runs == list(schedule(plan(suite, part))), "comparisons or order")
            memory(m)
            for (_, name, base, seed), s in zip(runs, m["runs"].values(), strict=True):
                words = s["input_sha256"], s["output_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words,
                    f"{name}: outputs",
                )
                cells[name, base].append(s)
            # Each part has its own copies, one per seed
            for path, entry in m["libraries"].items():
                name = Path(path).name
                require(libraries.setdefault(name, entry) == entry, f"{name} changed")
            others.append((m["python"], m["artifacts"], m["build"]))
        require(all(x == others[0] for x in others), "parts differ in build")
        stamp = others[0][2]
        copies = {
            f"numpy-{a}{alt}-s{s}.so": stamp[f"numpy-{a}{alt}.so"]
            for a in LIBRARIES
            for alt in LAYOUTS
            for s in SEEDS
        }
        timed = {name: entry["sha256"] for name, entry in libraries.items()}
        require(timed == copies, "the timed libraries are not those of the build")
        builds.append((others[0], libraries))
    require(all(b == builds[0] for b in builds), f"{suite}: sessions differ in build")
    require(
        sorted(cells) == sorted((n, b) for n in SUITES[suite] for b in baselines(n))
        and all(len(rows) == CELLS * len(found) for rows in cells.values()),
        f"{suite}: cells",
    )
    return builds[0], cells


def committed(root, artifacts, stamp):
    """Require that the committed sources made what was timed."""
    want = {WORKER: artifacts[str(WORKER)]} | {FILES / f: stamp[f] for f in SOURCES}
    for path, timed in want.items():
        now = digest((root / path).read_bytes())
        require(timed == now, f"{path} is not what was timed")


def nearly_sorted(results):
    """The table of the plan's class: microseconds for one array, and the ratios."""
    yield "| Input | Elements | NumPy, us | Patch, us | Ratio, median | Lowest to highest |"
    yield "|---|---|---|---|---|---|"
    worst = min(NEARLY, key=lambda n: span(results[n, "stock"], FIELDS[2])[0])
    for name in NEARLY:
        rows = results[name, "stock"]
        _, fill, n = name.split("-")
        arrays = ROWS // int(n)
        before, after, gain = (statistics.median(r[f] for r in rows) for f in FIELDS)
        low, high = span(rows, FIELDS[2])
        yield (
            f"| {fill} | {int(n):,} | {before / arrays / 1e3:.2f} | "
            f"{after / arrays / 1e3:.2f} | {gain:.2f} | {low:.2f} to {high:.2f} |"
        )
    yield f"The worst: {worst}, {span(results[worst, 'stock'], FIELDS[2])[0]:.2f}"


def new_memory(results):
    """The calls that get new memory from the system, next to those that keep theirs."""
    yield "| Call | NumPy, ms | Patch, ms | Ratio, median | Lowest to highest | Kept memory |"
    yield "|---|---|---|---|---|---|"
    for name in NEW:
        rows, kept = results[name, "stock"], results[name[len("new-") :], "stock"]
        before, after, gain = (statistics.median(r[f] for r in rows) for f in FIELDS)
        low, high = span(rows, FIELDS[2])
        yield (
            f"| {name[len('new-') :]} | {before / 1e6:.3f} | {after / 1e6:.3f} | {gain:.2f} | "
            f"{low:.2f} to {high:.2f} | {statistics.median(r[FIELDS[2]] for r in kept):.2f} |"
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    builds, results = [], {}
    for suite in SUITES:
        found = list(sessions(suite))
        built, cells = read(suite, found, REVISION)
        builds.append(built)
        results |= cells
        lost, accidents = [], []
        for (name, base), rows in cells.items():
            before, after, gain = (span(rows, f) for f in FIELDS)
            mark = judge(name, base, rows)
            if mark:
                (lost if mark == "BLOCKS" else accidents).append(name)
            if a.show:
                print(
                    f"{name:26}{base:8}{before[0] / 1e6:10.4f}-{before[1] / 1e6:<10.4f}"
                    f"{after[0] / 1e6:10.4f}-{after[1] / 1e6:<10.4f} ms"
                    f"{gain[0]:8.2f}-{gain[1]:<8.2f}{mark}"
                )
        print(
            f"{suite} at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired "
            f"blocks, {len(cells)} comparisons, {len(lost)} blocking losses, "
            f"accidents {accidents}, {sum(n for *_, n in found)} parts repeated"
        )
        require(not lost, f"blocking losses {lost}")
    require(all(b == builds[0] for b in builds), "all suites time one build")
    _, artifacts, stamp = builds[0][0]
    committed(ROOT.parent.parent, artifacts, stamp)
    for name in PRIMARY:
        rows = results[name, "stock"]
        low = min(r["bootstrap_95"][0] for r in rows)
        gain = span(rows, "median_speedup")
        text = f"primary {name}: {gain[0]:.2f}-{gain[1]:.2f}"
        print(f"{text}, lowest 95% bound {low:.2f}")
        require(low > 2, text)
    print(*nearly_sorted(results), *new_memory(results), sep="\n")


if __name__ == "__main__":
    main()
