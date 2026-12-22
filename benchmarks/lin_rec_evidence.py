"""Replay the LinRec sessions and the decisions of lin-rec-plan.md. See docs/lin-rec.md."""

import argparse
from collections import defaultdict
from pathlib import Path

from lin_rec import SEEDS, STORES, WAL_BUILDS, WAL_CELLS, WIDTH, kernel_cells
from record import load, require, validate

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "pending"
PRIMARY = [
    (f"recover-4096-{t}", b) for t in ("avx2", "znver5") for b in ("stock", "gcc")
]
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
REGISTER = {"sse2": 16, "avx2": 32, "znver5": 64}


def schedule(suite):
    """Every comparison of the plan, in the driver's order."""
    for alt in ("", "-alt"):
        for seed in SEEDS:
            if suite == "kernels":
                for loop, level, n, rows, base in kernel_cells():
                    yield f"bench-linrec{alt}", f"{loop}-{level}-{n}x{rows}", base, seed
            else:
                for page, _, _ in WAL_CELLS:
                    for level, builds in WAL_BUILDS.items():
                        for base in builds:
                            if base != "pass":
                                name = f"recover-{page}-{level}"
                                yield f"bench-wal{alt}", name, base, seed


def split(key):
    """Invert the driver's run name: label, comparison, baseline, seed."""
    for label in ("bench-linrec-alt", "bench-linrec", "bench-wal-alt", "bench-wal"):
        if key.startswith(label + "-"):
            name, seed = key[len(label) + 1 :].rsplit("-s", 1)
            name, base = name.removesuffix("-vs-pass").rsplit("-", 1)
            return label, name, base, int(seed)
    raise ValueError(f"unknown run {key}")


def longest(loop, level):
    """Elements of the longest block, from the table of the plan."""
    width = WIDTH.get(loop, 1)
    if loop in STORES:
        return REGISTER[level] // width
    return REGISTER[level] * (2 if width == 1 else 8) // width


def verdict(name, base):
    """What the plan says about a loss in this comparison."""
    loop, level, shape = name.split("-")
    if loop == "recover":
        return "expected" if base == "hand" else "unexpected"
    if base == "hand":
        return "expected"
    n = int(shape.split("x")[0])
    if n >= max(32, longest(loop, level)):
        return "BLOCKS"
    return "expected" if n < 64 else "unexpected"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def read(suite):
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu in CPUS:
        m = validate(load(ROOT / f"lin-rec-{suite}-{cpu}.tar.gz"))
        require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
        require(m["revision"].startswith(REVISION), "wrong revision")
        require(m["schedstat"] == "thread-self", "scheduler counters")
        runs = [split(key) for key in m["runs"]]
        require(runs == list(schedule(suite)), "comparisons or their order")
        for (label, name, base, seed), s in zip(runs, m["runs"].values(), strict=True):
            # All builds return the same bytes. A database is made anew for each
            # layout and session, and its log has a random salt, so only the
            # outputs of a recovery repeat.
            words = s["output_sha256"], suite == "wal" or s["input_sha256"]
            require(
                outputs.setdefault((name, seed), words) == words, f"{name}: outputs"
            )
            cells[name, base].append(s)
        files = {path.rsplit("-s", 1)[0] for path in m["libraries"]}
        require(3 * len(files) == len(m["libraries"]), "one library copy per seed")
        seen.append((m["artifacts"], m["libraries"]))
    require(seen[0] == seen[1], f"{suite}: sessions differ in build")
    require(all(len(rows) == 12 for rows in cells.values()), "cells per comparison")
    return seen[0][0]["LinRec.so"], cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    passes = set()
    for suite in ("wal", "kernels"):
        built, cells = read(suite)
        passes.add(built)
        lost, moved = defaultdict(list), []
        for (name, base), rows in cells.items():
            old, new, gain = (span(rows, f) for f in FIELDS)
            mark = verdict(name, base) + " loss" if gain[0] < 0.95 else ""
            if mark:
                lost[verdict(name, base)].append((name, base))
            if any(high > 1.25 * low for low, high in (old, new)):
                moved.append((name, base))
            if a.show:
                print(
                    f"{name:28} {base:5} {old[0]:10.4f}-{old[1]:<10.4f}"
                    f"{new[0]:10.4f}-{new[1]:<10.4f}{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
                )
        print(
            f"{suite} at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired blocks, "
            f"{len(cells)} comparisons, {len(lost['expected'])} expected losses, "
            f"{len(lost['unexpected'])} unexpected, {len(lost['BLOCKS'])} blocking, "
            f"{len(moved)} with an arm that moved over 1.25x"
        )
        if suite == "wal":
            for key in PRIMARY:
                low = min(r["bootstrap_95"][0] for r in cells[key])
                gain = span(cells[key], "median_speedup")
                print(
                    f"primary {key}: {gain[0]:.3f}-{gain[1]:.3f}, lowest 95% bound {low:.3f}"
                )
                require(low > 1.15, f"primary comparison {key}: {low}")
        if lost["unexpected"]:
            print(f"unexpected losses {lost['unexpected']}")
        require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")
    require(len(passes) == 1, "both suites time one pass")


if __name__ == "__main__":
    main()
