"""Replay the FRem sessions and the decisions of frem-plan.md. See docs/fmod.md."""

import argparse
from collections import defaultdict
from pathlib import Path

import resample
from frem import DUCK_TARGETS, QUERIES, SEEDS, loop_cells
from record import load, require, validate

resample.use()

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "848198ec"
PRIMARY = [(f"{t}-const", base) for t in DUCK_TARGETS for base in ("stock", "sleef")]
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(suite):
    """Every comparison of the plan, in the driver's order."""
    if suite == "loops":
        for alt in ("", "-alt"):
            for seed in SEEDS:
                for loop, level, real, n, kind, base in loop_cells():
                    name = f"{loop}-{level}-{real}-{kind}-{n}x{max(1, 2048 // n)}"
                    yield f"bench-frem{alt}", name, base, seed
        return
    for target in DUCK_TARGETS:
        for alt in ("", "-alt"):
            for seed in SEEDS:
                for name, _, bases in QUERIES:
                    for base in bases:
                        yield f"bench-duck{alt}", f"{target}-{name}", base, seed


def split(key):
    """Invert the driver's run name: label, comparison, baseline, seed."""
    for label in ("bench-frem-alt", "bench-frem", "bench-duck-alt", "bench-duck"):
        if key.startswith(label + "-"):
            name, seed = key[len(label) + 1 :].rsplit("-s", 1)
            name, base = name.removesuffix("-vs-pass").rsplit("-", 1)
            return label, name, base, int(seed)
    raise ValueError(f"unknown run {key}")


def expected(name):
    """The two kinds of loss that the plan names."""
    parts = name.split("-")
    if len(parts) != 5:
        return False
    return parts[3] == "huge" or (
        parts[3] == "large" and parts[4].split("x")[0] in ("3", "4")
    )


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def read(suite):
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu in CPUS:
        m = validate(load(ROOT / f"frem-{suite}-{cpu}.tar.gz"))
        require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
        require(m["revision"].startswith(REVISION), "wrong revision")
        require(m["schedstat"] == "thread-self", "scheduler counters")
        runs = [split(key) for key in m["runs"]]
        require(runs == list(schedule(suite)), "comparisons or their order")
        for (_, name, base, seed), s in zip(runs, m["runs"].values(), strict=True):
            # Both sessions, all layouts and all builds return the same bytes.
            words = s["input_sha256"], s["output_sha256"]
            require(
                outputs.setdefault((name, seed), words) == words, f"{name}: outputs"
            )
            cells[name, base].append(s)
        files = {path.rsplit("-s", 1)[0] for path in m["libraries"]}
        require(3 * len(files) == len(m["libraries"]), "one library copy per seed")
        seen.append((m["artifacts"], m["libraries"]))
    require(seen[0] == seen[1], f"{suite}: sessions differ in build")
    require(all(len(rows) == 12 for rows in cells.values()), "cells per comparison")
    return seen[0][0]["FRem.so"], cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    passes = set()
    for suite in ("duck", "loops"):
        built, cells = read(suite)
        passes.add(built)
        lost, blocked, moved = [], [], []
        for (name, base), rows in cells.items():
            old, new, gain = (span(rows, f) for f in FIELDS)
            loss = gain[0] < 0.95
            if loss:
                (lost if expected(name) else blocked).append((name, base))
            if any(high > 1.25 * low for low, high in (old, new)):
                moved.append((name, base))
            if a.show:
                mark = (
                    "  BLOCKS" if (name, base) in blocked else "  loss" if loss else ""
                )
                print(
                    f"{name:36} {base:5} {old[0]:10.4f}-{old[1]:<10.4f}"
                    f"{new[0]:10.4f}-{new[1]:<10.4f}{gain[0]:7.3f}-{gain[1]:<7.3f}{mark}"
                )
        print(
            f"{suite} at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired blocks, "
            f"{len(cells)} comparisons, {len(lost)} expected losses, {len(blocked)} blocking, "
            f"{len(moved)} with an arm that moved over 1.25x"
        )
        if suite == "duck":
            for key in PRIMARY:
                low = min(r["bootstrap_95"][0] for r in cells[key])
                gain = span(cells[key], "median_speedup")
                print(
                    f"primary {key}: {gain[0]:.3f}-{gain[1]:.3f}, lowest 95% bound {low:.3f}"
                )
                require(low > 1.15, f"primary comparison {key}: {low}")
        require(not blocked, f"blocking losses {blocked}")
    require(len(passes) == 1, "both suites time one pass")


if __name__ == "__main__":
    main()
