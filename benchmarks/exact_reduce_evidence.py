"""Replay the three sets of ExactReduce sessions. See docs/exact-reduce.md.

The first two sets broke the blocking rule of their plans. They are kept, and
this reader checks that they still show it.
"""

import argparse
from collections import defaultdict
from pathlib import Path

import resample
from exact_reduce import KNN_CELLS, KNN_LEVELS, SEEDS, WIDTH, kernel_cells
from record import load, require, validate

resample.use()

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
FIVE = [(f"dot_i-znver5-{n}", "stock") for n in ("24x1024", "25x983", "31x792", "32x768", "33x744")]  # fmt: skip
# set: (archive prefix, revision, smallest blocking length, blocking losses)
SETS = {
    1: ("", "f7dbed80", 32, [("power-znver5-64x384", "stock")]),
    2: ("v2-", "e3fb2748", 24, FIVE),
    3: ("v3-", "12a9125c", 24, []),
}
PRIMARY = "l2-768-unit-avx2", "gcc"
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(suite):
    """Comparisons of the second and third plans, in the driver's order."""
    for alt in ("", "-alt"):
        for seed in SEEDS:
            if suite == "kernels":
                for loop, level, n, rows, _, _, base in kernel_cells():
                    yield f"bench-reduce{alt}", f"{loop}-{level}-{n}x{rows}", base, seed
            else:
                for metric, dim, _, kind in KNN_CELLS:
                    for level in KNN_LEVELS:
                        for base in ("stock", "gcc"):
                            yield f"bench-knn{alt}", f"{metric}-{dim}-{kind}-{level}", base, seed  # fmt: skip


def split(key):
    """Invert the driver's run name: label, comparison, baseline, seed."""
    for label in ("bench-reduce-alt", "bench-reduce", "bench-knn-alt", "bench-knn"):
        if key.startswith(label + "-"):
            name, seed = key[len(label) + 1 :].rsplit("-s", 1)
            name, base = name.removesuffix("-vs-exact").rsplit("-", 1)
            return label, name, base, int(seed)
    raise ValueError(f"unknown run {key}")


def listed(number, name, base):
    """Whether the plan of this set expected or allowed this loss."""
    loop, level, shape = name.split("-")[:3]
    if base == "hand":
        return True
    trips = int(shape.split("x")[0])
    if number == 1:  # The first driver named rows by bytes.
        trips //= WIDTH.get(loop, 1)
    return (
        trips < SETS[number][2]
        or loop == "from"
        or (loop == "square_f" and trips == 65536)
        or (loop == "words" and level == "sse2" and trips in (24, 25))
        or (number == 1 and loop == "words" and trips == 32)
    )


def session(number, suite, cpu, outputs):
    prefix, revision, _, _ = SETS[number]
    m = validate(load(ROOT / f"exact-reduce-{prefix}{suite}-{cpu}.tar.gz"))
    require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
    require(m["revision"].startswith(revision), "wrong revision")
    require(m["schedstat"] == "thread-self", "scheduler counters")
    runs = [split(key) for key in m["runs"]]
    if number > 1:
        require(runs == list(schedule(suite)), "comparisons or their order")
    cells = defaultdict(list)
    for (_, name, base, seed), s in zip(runs, m["runs"].values(), strict=True):
        # Both sessions, all layouts and all builds return the same bytes.
        words = s["input_sha256"], s["output_sha256"]
        require(outputs.setdefault((name, seed), words) == words, f"{name}: outputs")
        cells[name, base].append(s)
    return m, runs, cells


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def read(number, suite):
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu in CPUS:
        m, runs, part = session(number, suite, cpu, outputs)
        seen.append((m["revision"], m["artifacts"], m["libraries"], runs))
        for key, rows in part.items():
            cells[key] += rows
    require(seen[0] == seen[1], f"{suite}: sessions differ in build or schedule")
    require(all(len(rows) == 12 for rows in cells.values()), "cells per comparison")
    if number == 3:
        files = {path.rsplit("-s", 1)[0] for path in m["libraries"]}
        require(3 * len(files) == len(m["libraries"]), "one library copy per seed")
    return m, cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", type=int, choices=SETS, help="print one set in full")
    a = p.parse_args()
    passes = {}
    for number, (_, revision, _, blocking) in SETS.items():
        lost, blocked, moved, total = 0, [], 0, 0
        for suite in ("kernels", "knn"):
            m, cells = read(number, suite)
            passes[number] = m["artifacts"]["ExactReduce.so"]
            total += sum(map(len, cells.values()))
            if suite == "knn":
                rows = cells[PRIMARY]
                low = min(r["bootstrap_95"][0] for r in rows)
                require(low > 1.15, f"primary comparison: {low}")
                primary = *span(rows, "median_speedup"), low
            for (name, base), rows in cells.items():
                spans = [span(rows, f) for f in FIELDS]
                loss = spans[2][0] < 0.95
                bad = loss and (suite == "knn" or not listed(number, name, base))
                lost += loss
                blocked += [(name, base)] * bad
                moved += any(high > 1.25 * low for low, high in spans[:2])
                if a.show == number:
                    old, new, gain = spans
                    print(
                        f"{name:28} {base:5} {old[0]:12.4f}-{old[1]:<12.4f}"
                        f"{new[0]:12.4f}-{new[1]:<12.4f}{gain[0]:7.3f}-{gain[1]:<7.3f}"
                        f"{'  BLOCKS' if bad else '  loss' if loss else ''}"
                    )
        require(blocked == blocking, f"set {number}: blocking losses {blocked}")
        print(
            f"set {number} at {revision}: {total} runs of 30 paired blocks, "
            f"primary {primary[0]:.3f}-{primary[1]:.3f} (lowest 95% bound "
            f"{primary[2]:.3f}), {lost} losses, {len(blocked)} blocking, "
            f"{moved} comparisons with an arm that moved over 1.25x"
        )
    require(passes[2] == passes[3] != passes[1], "the last two sets time one pass")


if __name__ == "__main__":
    main()
