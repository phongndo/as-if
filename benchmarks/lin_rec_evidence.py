"""Replay the LinRec sessions and the decisions of lin-rec-plan.md. See docs/lin-rec.md."""

import argparse
from collections import defaultdict
from pathlib import Path

from lin_rec import PARTS, SEEDS, STORES, WAL_BUILDS, WIDTH, plan
from parts import load_parts
from record import load, require, validate

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "a545ed18"
# The sessions that blocked: revision, losses by kind, and cells to show. The first led the pass
# to decline running sums in blocks of four words, and its losses in one layout are accidents.
# The second lost where the pass does nothing, which the third plan calls a control.
BLOCKED = {
    "first": (
        "64a7631f",
        {
            "BLOCKS": {"sum32-sse2-32x128", "sum32-sse2-33x124"},
            "accident": {
                f"sum64-avx2-{s}" for s in ("32x64", "33x62", "48x42", "64x32")
            },
        },
        ("sum32-sse2-32x128", "sum32-sse2-1024x4", "sum64-avx2-1024x2"),
    ),
    "second": (
        "9dd316f1",
        {"BLOCKS": {f"sum32-sse2-{s}" for s in ("100x40", "128x32", "256x16")}},
        ("sum32-sse2-32x128", "sum32-sse2-100x40"),
    ),
}
LAYOUTS = 2 * len(SEEDS)
PRIMARY = [
    (f"recover-4096-{t}", b) for t in ("avx2", "znver5") for b in ("stock", "gcc")
]
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
REGISTER = {"sse2": 16, "avx2": 32, "znver5": 64}


def schedule(suite, todo):
    """The comparisons of a part, in the driver's order."""
    for alt, cells in todo:
        for seed in SEEDS:
            if suite == "kernels":
                for loop, level, n, rows, base in cells:
                    yield f"bench-linrec{alt}", f"{loop}-{level}-{n}x{rows}", base, seed
            else:
                for page, _, _ in cells:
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


def judge(name, base, rows, controls=()):
    """The verdict on a comparison, or nothing if no cell lost."""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if base == "stock" and name.rsplit("-", 1)[0] in controls:
        return "control"
    mark = verdict(name, base)
    if mark == "BLOCKS" and all(
        sum(lost[i : i + LAYOUTS]) < 2 for i in range(0, len(lost), LAYOUTS)
    ):
        return "accident"
    return mark


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def sessions(suite):
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"lin-rec-{suite}-{cpu}.tar.gz")
        require(len(parts) == PARTS[suite], f"{suite}: parts")
        yield cpu, [(m, plan(suite, i)) for i, m in enumerate(parts)], len(excluded)


def read(suite, found, revision):
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        artifacts, libraries = [], {}
        same = parts[0][0].get("controls", [])
        for m, todo in parts:
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            require(m.get("controls", []) == same, "parts differ in controls")
            runs = [split(key) for key in m["runs"]]
            require(runs == list(schedule(suite, todo)), "comparisons or their order")
            for (_, name, base, seed), s in zip(runs, m["runs"].values(), strict=True):
                # All builds return the same bytes. A database is made anew for each
                # layout and session, and its log has a random salt, so only the
                # outputs of a recovery repeat.
                words = s["output_sha256"], suite == "wal" or s["input_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words, f"{name}: outputs"
                )
                cells[name, base].append(s)
            artifacts.append(m["artifacts"])
            for path, entry in m["libraries"].items():
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
        require(all(a == artifacts[0] for a in artifacts), "parts differ in build")
        files = {path.rsplit("-s", 1)[0] for path in libraries}
        require(3 * len(files) == len(libraries), "one library copy per seed")
        seen.append((artifacts[0], libraries, same))
    require(all(s == seen[0] for s in seen), f"{suite}: sessions differ in build")
    count = LAYOUTS * len(found)
    require(all(len(rows) == count for rows in cells.values()), "cells per comparison")
    return *seen[0], cells


def hashes(libraries):
    return {entry["sha256"] for entry in libraries.values()}


def blocked(turn, timed):
    """A session that blocked its plan"""
    revision, losses, shown = BLOCKED[turn]
    path = ROOT / f"lin-rec-{turn}-kernels-11.tar.gz"
    if turn == "first":
        parts = [(validate(load(path)), plan("kernels"))]
    else:
        parts = [(m, plan("kernels", i)) for i, m in enumerate(load_parts(path)[0])]
    artifacts, libraries, _, cells = read("kernels", [(11, parts, 0)], revision)
    if turn == "first":
        # Two sessions of the second plan timed these libraries again by mistake.
        require(not hashes(libraries) & timed, "libraries of the first pass")
    found = defaultdict(set)
    for (name, base), rows in cells.items():
        found[judge(name, base, rows)].add(name)
    require(all(found[k] == v for k, v in losses.items()), f"losses of the {turn} plan")
    gains = {k: span(cells[k, "stock"], "median_speedup") for k in shown}
    shown = ", ".join(f"{k} {a:.3f}-{b:.3f}" for k, (a, b) in gains.items())
    built = artifacts["LinRec.so"][:8]
    print(f"{turn} plan, pass {built} at {revision}: blocked. {shown}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    passes, timed = set(), set()
    for suite in ("wal", "kernels"):
        found = list(sessions(suite))
        artifacts, libraries, controls, cells = read(suite, found, REVISION)
        require(bool(controls) == (suite == "kernels"), f"{suite}: controls")
        passes.add(artifacts["LinRec.so"])
        timed |= hashes(libraries)
        lost, moved = defaultdict(list), []
        for (name, base), rows in cells.items():
            old, new, gain = (span(rows, f) for f in FIELDS)
            if mark := judge(name, base, rows, controls):
                lost[mark].append((name, base))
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
            f"{len(lost['unexpected'])} unexpected, {len(lost['accident'])} accidents, "
            f"{len(lost['control'])} in controls, {len(lost['BLOCKS'])} blocking, "
            f"{len(moved)} with an arm that moved over 1.25x, "
            f"{sum(n for _, _, n in found)} parts repeated"
        )
        if suite == "wal":
            for key in PRIMARY:
                low = min(r["bootstrap_95"][0] for r in cells[key])
                gain = span(cells[key], "median_speedup")
                print(
                    f"primary {key}: {gain[0]:.3f}-{gain[1]:.3f}, lowest 95% bound {low:.3f}"
                )
                require(low > 1.15, f"primary comparison {key}: {low}")
        if controls:
            print(f"controls: {', '.join(controls)}")
        for kind in ("unexpected", "accident", "control"):
            if lost[kind]:
                print(f"{kind}: {lost[kind]}")
        require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")
    require(len(passes) == 1, "both suites time one pass")
    for turn in BLOCKED:
        blocked(turn, timed)


if __name__ == "__main__":
    main()
