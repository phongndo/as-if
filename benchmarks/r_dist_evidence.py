"""Replay the dist() sessions and the decisions of r-dist-plan.md."""

import argparse
from collections import defaultdict
from pathlib import Path

from parts import load_parts
from r_dist import ALTS, CASES, DECLINED, PARTS, SEEDS, TARGETS, plan
from record import require

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "pending"  # the lead writes the revision of the two sessions here
PRIMARY = {"v1-dist": 2.5, "v1-tree": 1.3}
LAYOUTS = len(ALTS) * len(SEEDS)
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(part):
    """The comparisons of a part, in the driver's order."""
    for target, alt, cases in plan(part):
        for seed in SEEDS:
            for name, _, _ in cases:
                yield (
                    f"{target}-{name}",
                    seed,
                    f"bench-rdist{alt}-{target}-{name}-stock-vs-patch-s{seed}",
                )


def read(paths):
    """The cells of every comparison, session by session, and the number of repeated parts."""
    outputs, seen, cells, repeated = {}, [], defaultdict(list), 0
    for path, cpu in zip(paths, CPUS, strict=True):
        parts, excluded = load_parts(path)
        require(len(parts) == PARTS, "number of parts")
        repeated += len(excluded)
        artifacts, libraries = [], {}
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(REVISION), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            loops = sorted(f"{plan(i)[0][0]}-{c}" for c in DECLINED)
            require(m["controls"] == loops, "a declined loop is not the code of R")
            todo = list(schedule(i))
            require(
                list(m["runs"]) == [key for _, _, key in todo],
                "comparisons or their order",
            )
            for name, seed, key in todo:
                s = m["runs"][key]
                # Both targets have their own bits, both link orders and sessions the same.
                words = s["input_sha256"], s["output_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words, f"{name}: outputs"
                )
                cells[name].append(s)
            artifacts.append(m["artifacts"])
            for file, entry in m["libraries"].items():
                require(
                    libraries.setdefault(Path(file).name, entry) == entry,
                    f"{file} changed",
                )
        require(all(a == artifacts[0] for a in artifacts), "parts differ in build")
        require(
            len(libraries) == 2 * len(TARGETS) * len(ALTS) * len(SEEDS),
            "one library copy per seed",
        )
        seen.append((artifacts[0], libraries))
    require(seen[0] == seen[1], "sessions differ in build")
    require(len(cells) == len(TARGETS) * len(CASES), "comparisons")
    count = len(CPUS) * LAYOUTS
    require(all(len(rows) == count for rows in cells.values()), "cells per comparison")
    return cells, repeated


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def often(marks):
    """Whether at least two of the six cells of one session are marked."""
    return any(sum(marks[i : i + LAYOUTS]) >= 2 for i in range(0, len(marks), LAYOUTS))


def judge(name, rows):
    """What the plan says about the losses of a comparison, and the gains of a declined one."""
    gains = [r["median_speedup"] for r in rows]
    lost = [g < 0.95 for g in gains]
    won = [g > 1.05 for g in gains]
    if often(lost):
        return "BLOCKS"
    if name.split("-", 1)[1] in DECLINED and often(won):
        return "HARNESS"
    return "accident" if any(lost) else ""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    cells, repeated = read([ROOT / f"r-dist-{cpu}.tar.gz" for cpu in CPUS])
    found, moved = defaultdict(list), []
    for name, rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        if mark := judge(name, rows):
            found[mark].append(name)
        if any(high > 1.25 * low for low, high in (old, new)):
            moved.append(name)
        if a.show:
            print(
                f"{name:18} {old[0]:14.0f}-{old[1]:<14.0f}{new[0]:14.0f}-{new[1]:<14.0f}"
                f"{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
            )
    print(
        f"{sum(map(len, cells.values()))} runs of 30 paired blocks at {REVISION}, "
        f"{len(cells)} comparisons, {len(found['BLOCKS'])} blocking losses, "
        f"{len(found['accident'])} accidents, {len(found['HARNESS'])} declined cases that gained, "
        f"{len(moved)} with an arm that moved over 1.25x, {repeated} parts repeated"
    )
    for name, bound in PRIMARY.items():
        low = min(r["bootstrap_95"][0] for r in cells[name])
        gain = span(cells[name], "median_speedup")
        print(
            f"primary {name}: {gain[0]:.3f}-{gain[1]:.3f}, lowest 95% bound {low:.3f}"
        )
        require(low > bound, f"primary comparison {name}: {low}")
    for kind, names in (("accidents", found["accident"]), ("moved", moved)):
        if names:
            print(f"{kind}: {names}")
    stop = found["BLOCKS"] + found["HARNESS"]
    require(not stop, f"blocking: {stop}")


if __name__ == "__main__":
    main()
