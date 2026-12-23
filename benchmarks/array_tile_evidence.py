"""Replay the array function sessions and the decisions of array-tile-plan.md."""

import argparse
from collections import defaultdict
from pathlib import Path

import resample
from array_tile import ALTS, QUERIES, TARGETS
from frem import SEEDS
from record import load, require, validate

resample.use()

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "36c51efc"
PRIMARY = [(f"{t}-cosine", base) for t in TARGETS for base in ("stock", "gcc")]
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule():
    """Every comparison of the plan, in the driver's order."""
    for target in TARGETS:
        for alt in ALTS:
            for seed in SEEDS:
                for name, _, bases in QUERIES:
                    for base in bases:
                        yield f"bench-array{alt}-{target}-{name}-{base}-vs-tile-s{seed}"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    p.add_argument(
        "archives", nargs="*", type=Path, help="other archives than the evidence"
    )
    a = p.parse_args()
    paths = a.archives or [ROOT / f"array-tile-{cpu}.tar.gz" for cpu in CPUS]
    outputs, seen, cells = {}, [], defaultdict(list)
    for path, cpu in zip(paths, CPUS, strict=True):
        m = validate(load(path))
        require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
        require(REVISION and m["revision"].startswith(REVISION), "wrong revision")
        require(list(m["runs"]) == list(schedule()), "comparisons or their order")
        for key, s in m["runs"].items():
            name, base = key.split("-vs-tile-s")[0].split("-", 2)[2].rsplit("-", 1)
            name = name.removeprefix("alt-")
            # Both sessions, all layouts and all builds return the same bytes.
            words = s["input_sha256"], s["output_sha256"]
            require(
                outputs.setdefault((name, s["seed"]), words) == words,
                f"{name}: outputs",
            )
            cells[name, base].append(s)
        seen.append((m["artifacts"], m["libraries"], m["vectors"]))
    require(seen[0] == seen[1], "sessions differ in build or data")
    require(all(len(rows) == 12 for rows in cells.values()), "cells per comparison")
    blocked, slower, moved = [], [], []
    for (name, base), rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        if gain[0] < 0.95:
            # The lanes change results, so they are a comparison and not a baseline.
            (slower if base == "lanes" else blocked).append((name, base))
        if any(high > 1.25 * low for low, high in (old, new)):
            moved.append((name, base))
        if a.show:
            print(
                f"{name:18} {base:5} {old[0]:9.2f}-{old[1]:<9.2f}{new[0]:9.2f}-{new[1]:<9.2f}"
                f"{gain[0]:7.3f}-{gain[1]:<7.3f}"
            )
    print(
        f"{sum(map(len, cells.values()))} runs of 30 paired blocks, {len(cells)} comparisons, "
        f"{len(slower)} slower than the lanes, {len(blocked)} blocking, "
        f"{len(moved)} with an arm that moved over 1.25x"
    )
    for key in PRIMARY:
        low = min(r["bootstrap_95"][0] for r in cells[key])
        gain = span(cells[key], "median_speedup")
        print(f"primary {key}: {gain[0]:.3f}-{gain[1]:.3f}, lowest 95% bound {low:.3f}")
        require(low > 1.15, f"primary comparison {key}: {low}")
    require(not blocked, f"blocking losses {blocked}")


if __name__ == "__main__":
    main()
