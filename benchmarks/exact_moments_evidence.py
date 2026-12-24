"""Replay the sessions and the decisions of exact-moments-plan.md. See docs/exact-moments.md."""

import argparse
from collections import defaultdict
from pathlib import Path

from exact_moments import (
    ARMS,
    CONTROLLER,
    DECLINED,
    LAYOUTS,
    PARTS,
    SEEDS,
    SOURCES,
    WAIT,
    library,
    plan,
)
from parts import load_parts
from record import require
from trial import digest

HERE = Path(__file__).parent
ROOT = HERE / "evidence"
CPUS = (11, 14)
# The suites have a revision each, see "What changed" in the plan.
REVISIONS = {
    "calls": "64970ed92c5c0cb13883b4e6665d14642418864a",
    "program": "7e0af31de8d289c8f62b011ff924975b9e16ba2d",
}
PRIMARY = [
    (f"{f}-floats-{n}", base)
    for f in ("mean", "stdev")
    for n in (10, 1000)
    for base in ("stock", "python")
]
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
# The runs of a comparison in one session
RUNS = len(LAYOUTS) * len(SEEDS)


def title(suite, cell):
    """The name of a comparison and its baseline"""
    name, kind, n, base = cell if suite == "calls" else ("program", *cell, "stock")
    return f"{name}-{kind.__name__}-{n}", base


def schedule(suite, todo):
    """The run names of a plan, in the driver's order"""
    for alt, cells in todo:
        for seed in SEEDS:
            for cell in cells:
                name, base = title(suite, cell)
                yield f"bench-moments{alt}-{name}-{base}-vs-patch-s{seed}"


def judge(name, rows):
    """What the plan says about the runs of a comparison, or nothing if none lost"""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if name.split("-")[1] in [kind.__name__ for kind in DECLINED]:
        return "BLOCKS"
    if any(sum(lost[i : i + RUNS]) >= 2 for i in range(0, len(lost), RUNS)):
        return "BLOCKS"
    return "accident"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def built(m):
    """The timed libraries are those that build.sh made from the committed sources."""
    stamp = m["artifacts"]
    for name in SOURCES:
        now = digest((HERE.parent / name).read_bytes())
        require(stamp.get(name) == now, f"built from another {name}")
    known = {
        library(a, alt).stem: str(library(a, alt)) for a in ARMS for alt in LAYOUTS
    }
    for path, entry in m["libraries"].items():
        name = known.get(Path(path).name.rsplit("-s", 1)[0])
        require(stamp.get(name) == entry["sha256"], f"{path} is not from the build")


def waits(suite, m):
    """Programs ran without the script on their CPU, and hardly waited for it."""
    if suite == "calls":
        require("controller_cpu" not in m, "calls run in the script itself")
        return
    require(m["controller_cpu"] == CONTROLLER, "the script's CPU")
    require(list(m["waits"]) == list(m["runs"]), "waits of all programs")
    for spent, wait in m["waits"].values():
        require(spent > 0 and 0 <= wait <= WAIT * spent, "a program waited")


def sessions(suite):
    """The parts of both sessions, and how many were excluded for their host"""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"exact-moments-{suite}-{cpu}.tar.gz")
        require(len(parts) == PARTS[suite], f"{suite}: parts")
        yield cpu, [(m, plan(suite, i)) for i, m in enumerate(parts)], len(excluded)


def read(suite, found, revision):
    """The files of the build, and the runs of each comparison"""
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        libraries, names = {}, []
        for m, todo in parts:
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            require(m["artifacts"] == parts[0][0]["artifacts"], "parts differ in build")
            built(m)
            waits(suite, m)
            names += m["runs"]
            require(
                list(m["runs"]) == list(schedule(suite, todo)), "runs or their order"
            )
            order = [(c, seed) for _, cs in todo for seed in SEEDS for c in cs]
            for (cell, seed), s in zip(order, m["runs"].values(), strict=True):
                # The results of stock CPython, whatever the baseline, layout and session
                words = s["output_sha256"], s["input_sha256"]
                key = title(suite, cell)
                same = outputs.setdefault((key[0], seed), words) == words
                require(same, f"{key}: outputs")
                cells[key].append(s)
            for path, entry in m["libraries"].items():
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
        # The parts together are the whole plan, each run once.
        whole = list(schedule(suite, plan(suite)))
        require(sorted(names) == sorted(whole), f"{suite}: comparisons of a session")
        require(len(libraries) == len(ARMS) * RUNS, "one library copy per seed")
        seen.append((parts[0][0]["artifacts"], libraries))
    require(all(s == seen[0] for s in seen), f"{suite}: sessions differ in build")
    count = RUNS * len(found)
    require(all(len(rows) == count for rows in cells.values()), "runs per comparison")
    return seen[0][0], cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    builds, blocks = [], []
    for suite in ("calls", "program"):
        found = list(sessions(suite))
        files, cells = read(suite, found, REVISIONS[suite])
        builds.append(files)
        lost = defaultdict(list)
        for (name, base), rows in cells.items():
            old, new, gain = (span(rows, f) for f in FIELDS)
            mark = judge(name, rows)
            if mark:
                lost[mark].append((name, base))
            if a.show or mark:
                print(
                    f"{name:24} {base:6} {old[0]:12.2f}-{old[1]:<12.2f}"
                    f"{new[0]:12.2f}-{new[1]:<12.2f}{gain[0]:8.2f}-{gain[1]:<8.2f} {mark}"
                )
        print(
            f"{suite} at {REVISIONS[suite]}: {sum(map(len, cells.values()))} runs of 30 paired "
            f"blocks, {len(cells)} comparisons, {len(lost['accident'])} accidents, "
            f"{len(lost['BLOCKS'])} blocking, {sum(n for _, _, n in found)} parts repeated"
        )
        blocks += lost["BLOCKS"]
        for key in PRIMARY if suite == "calls" else ():
            low = min(r["bootstrap_95"][0] for r in cells[key])
            gain = span(cells[key], "median_speedup")
            print(
                f"primary {' '.join(key)}: {gain[0]:.2f}-{gain[1]:.2f}, "
                f"lowest 95% bound {low:.2f}"
            )
            require(low > 1.5, f"primary comparison {key}: {low}")
    require(not blocks, f"blocking losses {blocks}")
    require(builds[0] == builds[1], "both suites time one build")


if __name__ == "__main__":
    main()
