"""Replay the sessions and the decisions of accumulate-plan.md. See docs/accumulate.md."""

import argparse
import math
import re
import statistics
from collections import defaultdict
from itertools import chain
from pathlib import Path

from accumulate import (
    ARMS,
    FILES,
    LAYOUTS,
    MEMORY,
    PAIRS,
    PARTS,
    SEEDS,
    SOURCES,
    SUITES,
    WORKER,
    plan,
    settled,
)
from pages import says
from parts import load_parts
from record import measurements, require, validate
from trial import digest, wait_ok

ROOT = Path(__file__).with_name("evidence")
PAGE = "docs/accumulate.md"
SIDES = "baseline", "candidate"
# Of the 225 pairs of an even and an odd block. In fewer than one of 1,000 orders of the
# blocks so few go against the medians of the two halves, see the test.
MIXED = 37
CPUS = (11, 14)
# The suites have a revision each, see "What changed" in the plan
REVISIONS = {
    "calls": "6e54154d65c857936548b138b904382d73900223",
    "programs": "611082f2f45627804f72310067691a719a8ab34f",
}
# Sessions that blocked: suite, revision, and the comparisons with a blocking loss. They ran with
# glibc's defaults and hold no page faults.
BLOCKED = {
    "first-programs": (
        "programs",
        "6e54154d65c857936548b138b904382d73900223",
        [("sauvola-720p", ("stock", "lanes"))],
    )
}
DEFAULTS = {"calls", *BLOCKED}  # sessions with glibc's own limits
PRIMARY = [
    "cumsum-1000x100",
    "cumsum-1000x1000",
    "cumsum-1500x2000",
    "integral-512",
    "integral-1080p",
]
CELLS = len(LAYOUTS) * len(SEEDS)  # of a comparison in one session
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
KEY = re.compile(r"(bench-accumulate(?:-alt)?)-(.+)-(\w+)-vs-(\w+)-s(\d+)")


def split(key):
    """Invert the driver's run name: label, call, the two builds, seed."""
    found = KEY.fullmatch(key)
    if found is None:
        raise ValueError(f"unknown run {key}")
    label, name, base, new, seed = found.groups()
    return label, name, (base, new), int(seed)


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for alt, calls in todo:
        for seed in SEEDS:
            for name in calls:
                for pair in PAIRS:
                    yield f"bench-accumulate{alt}", name, pair, seed


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def kept(name):
    """Whether the patch leaves the call to the original loop, so that it can only lose."""
    return name.startswith("kept-") or name == "frame-cumsum-narrow"


def judge(name, rows):
    """The plan's word for a comparison. Its cells come by session, layout and seed."""
    gains = [r["median_speedup"] for r in rows]
    lost = [g < 0.95 for g in gains]
    if any(sum(lost[i : i + CELLS]) >= 2 for i in range(0, len(lost), CELLS)):
        return "BLOCKS"
    if kept(name) and statistics.median(gains) < 0.97:
        return "BLOCKS"
    return "accident" if any(lost) else ""


def checked(files):
    """A validated part, with the times of both builds in the order of the blocks."""
    m = validate(files)
    for key, s in m["runs"].items():
        rows = measurements(files[f"{key}.csv"], key)
        s["blocks"] = [[int(r[f"{side}_ns"]) for r in rows] for side in SIDES]
    return m


def sessions(name):
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"accumulate-{name}-{cpu}.tar.gz", checked)
        yield cpu, parts, len(excluded)


def memory(m, defaults):
    """The workers kept their memory, or ran with glibc's defaults before that was a rule."""
    if defaults:
        require("memory" not in m, "limits of the allocator")
        return
    require(m.get("memory") == MEMORY, "limits of the allocator")
    for key, s in m["runs"].items():
        _, name, pair, _ = split(key)
        require(
            list(s["faults"]) == list(pair)
            and all(len(blocks) == 30 for blocks in s["faults"].values()),
            f"{key}: page faults of each block",
        )
        require(settled(name, s["faults"]), f"{key}: too many page faults")


def read(suite, found, revision, defaults=False):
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
            memory(m, defaults)
            runs = [split(key) for key in m["runs"]]
            require(runs == list(schedule(plan(suite, part))), "comparisons or order")
            for (_, name, pair, seed), s in zip(runs, m["runs"].values(), strict=True):
                words = s["input_sha256"], s["output_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words,
                    f"{name}: outputs",
                )
                cells[name, pair].append(s)
            # Each part has its own copies, one per seed
            for path, entry in m["libraries"].items():
                name = Path(path).name
                require(libraries.setdefault(name, entry) == entry, f"{name} changed")
            others.append((m["python"], m["artifacts"], m["build"]))
        require(all(x == others[0] for x in others), "parts differ in build")
        stamp = others[0][2]
        copies = {
            f"numpy-{a}{alt}-s{s}.so": stamp[f"numpy-{a}{alt}.so"]
            for a in ARMS
            for alt in LAYOUTS
            for s in SEEDS
        }
        timed = {name: entry["sha256"] for name, entry in libraries.items()}
        require(timed == copies, "the timed libraries are not those of the build")
        builds.append((others[0], libraries))
    require(all(b == builds[0] for b in builds), f"{suite}: sessions differ in build")
    require(
        sorted(cells) == sorted((n, p) for n in SUITES[suite] for p in PAIRS)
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


def halves(times):
    """The faster and the slower half of the blocks, or nothing if they do not alternate."""
    fast, slow = sorted((times[::2], times[1::2]), key=statistics.median)
    against = sum((x > y) + (x == y) / 2 for x in fast for y in slow)
    apart = statistics.median(slow) >= 1.02 * statistics.median(fast)
    return (fast, slow) if apart and against < MIXED else ()


def alternating(cells):
    """What the page says of the builds that alternate between two times."""
    steps = []
    for r in chain(*cells.values()):
        both = [tuple(map(statistics.median, halves(t) or (t, t))) for t in r["blocks"]]
        steps.append(max(slow / fast for fast, slow in both))
    return (
        f"In {sum(s > 1 for s in steps)} of their {len(steps)} comparisons the blocks of a build "
        f"alternate between two times, the longer up to {max(steps):.2f} times the shorter."
    )


def in_fast_blocks(run):
    old, new = (statistics.median((halves(t) or (t,))[0]) for t in run["blocks"])
    return old / new


def states(cells):
    """What the page says of the two times that these calls of 8 MB take."""
    fast, slow = [], []
    for pair in PAIRS:
        some = [r for f in ("cumsum", "cumprod") for r in cells[f"{f}-1000x1000", pair]]
        runs = sorted((r[FIELDS[1]], r[FIELDS[0]]) for r in some)
        cut = max(range(1, len(runs)), key=lambda i: runs[i][0] / runs[i - 1][0])
        fast, slow = fast + runs[:cut], slow + runs[cut:]
        both = max(b for _, b in runs[:cut]) < min(b for _, b in runs[cut:])
        require(both, "the baseline is not slower in the same runs")
    return (
        f"In {len(slow)} of their {len(fast + slow)} runs the patched build takes "
        f"{min(slow)[0]:.2f} to {max(slow)[0]:.2f} ns a number, in the others "
        f"{min(fast)[0]:.2f} to {max(fast)[0]:.2f}."
    )


def blocked(turn):
    """Sessions that blocked their plan: the loss, and the gains with glibc's defaults."""
    suite, revision, losses = BLOCKED[turn]
    built, cells = read(suite, list(sessions(turn)), revision, defaults=True)
    found = [key for key, rows in cells.items() if judge(key[0], rows) == "BLOCKS"]
    require(found == losses, f"{turn}: blocking losses {found}")
    print(f"{turn} at {revision[:8]}: blocked by {found}")
    for name, pair in ((name, pair) for name, _ in losses for pair in PAIRS):
        rows = cells[name, pair]
        gains = [
            f"seed {seed} {low:.2f}-{high:.2f}"
            for seed in SEEDS
            for low, high in [span([r for r in rows if r["seed"] == seed], FIELDS[2])]
        ]
        print(f"{name} against {pair[0]} with glibc's defaults: {', '.join(gains)}")
    return built


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    builds, results, said, least = [], {}, [], math.inf
    for suite in SUITES:
        found = list(sessions(suite))
        revision = REVISIONS[suite]
        built, cells = read(suite, found, revision, suite in DEFAULTS)
        builds.append(built)
        results |= cells
        lost, accidents = [], []
        for (name, (base, new)), rows in cells.items():
            before, after, gain = (span(rows, f) for f in FIELDS)
            mark = judge(name, rows)
            if mark:
                (lost if mark == "BLOCKS" else accidents).append((name, base))
            if a.show:
                print(
                    f"{name:24} {base:8} {before[0]:10.3f}-{before[1]:<10.3f}"
                    f"{new:6}{after[0]:10.3f}-{after[1]:<10.3f}"
                    f"{gain[0]:8.2f}-{gain[1]:<8.2f}{mark}"
                )
        print(
            f"{suite} at {revision[:8]}: {sum(map(len, cells.values()))} runs of 30 paired "
            f"blocks, {len(cells)} comparisons, {len(lost)} blocking losses, "
            f"accidents {accidents}, {sum(n for *_, n in found)} parts repeated"
        )
        require(not lost, f"blocking losses {lost}")
        said.append(alternating(cells))
    builds += map(blocked, BLOCKED)
    require(all(b == builds[0] for b in builds), "all sessions time one build")
    _, artifacts, stamp = builds[0][0]
    committed(ROOT.parent.parent, artifacts, stamp)
    for name in PRIMARY:
        for pair in PAIRS:
            rows = results[name, pair]
            low = min(r["bootstrap_95"][0] for r in rows)
            gain = span(rows, "median_speedup")
            text = f"primary {name} against {pair[0]}: {gain[0]:.2f}-{gain[1]:.2f}"
            print(f"{text}, lowest 95% bound {low:.2f}")
            require(low > 1.5, text)
            least = min(least, *map(in_fast_blocks, rows))
    text = (
        "Counting only the faster half of the blocks, every run of a primary cell stays"
    )
    said += [f"{text} above {math.floor(10 * least) / 10}.", states(results)]
    print(*said, sep="\n")
    says(PAGE, said)


if __name__ == "__main__":
    main()
