"""Replay the sessions of pandas-windows-plan.md and its decisions. See docs/pandas-windows.md."""

import argparse
from collections import defaultdict
from pathlib import Path

from pandas_windows_cells import ARMS, PARTS, SEEDS, cells, path, plan, title
from parts import load_parts
from record import require

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "0" * 40  # of the sessions
RUNS = len(ARMS) * len(SEEDS)
PRIMARY = ("mean-3331x143-groups", "mean-10000xabout10-groups")
# Both arms run the same code of pandas there: rolling without groups.
CONTROLS = {title(c) for c in cells() if path(c) == "none"}
FILES = {
    "benchmarks/pandas/grouped_windows.py",
    "pandas.core.indexers.objects",
    "pandas.core.window.rolling",
    "pandas._libs.window.indexers",
    "pandas._libs.window.aggregations",
}
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for arm, some in todo:
        for seed in SEEDS:
            for cell in some:
                yield f"pandas-{title(cell)}-stock-vs-{arm}-s{seed}", title(cell), seed


def judge(name, rows):
    """The verdict on a comparison, or nothing if no run lost."""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if name in CONTROLS:
        return "control"
    # One of the six runs of a session is noise.
    if all(sum(lost[i : i + RUNS]) < 2 for i in range(0, len(lost), RUNS)):
        return "accident"
    return "BLOCKS"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"pandas-windows-{cpu}.tar.gz")
        yield cpu, parts, len(excluded)


def read(found, revision):
    """The runs of each comparison, session after session."""
    outputs, seen, rows = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first = parts[0]
        require(set(first["artifacts"]) == FILES, "files")
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            for field in ("artifacts", "packages", "libraries"):
                require(m[field] == first[field], f"parts differ in {field}")
            todo = plan(i)
            want = list(schedule(todo))
            require(list(m["runs"]) == [key for key, _, _ in want], "runs or order")
            for key, cell, seed in want:
                s = m["runs"][key]
                pair = s["input_sha256"], s["output_sha256"]
                same = outputs.setdefault((cell, seed), pair) == pair
                require(same, f"{key}: outputs")
                rows[cell].append(s)
        seen.append([first[f] for f in ("artifacts", "packages", "libraries")])
    require(all(s == seen[0] for s in seen), "the sessions differ in files")
    count = RUNS * len(found)
    require(all(len(r) == count for r in rows.values()), "runs per comparison")
    return rows


def report(runs, everything=False):
    """A line for each loss, or for every comparison; and the losses."""
    lines, lost = [], defaultdict(list)
    for name, rows in runs.items():
        mark = judge(name, rows)
        if mark:
            lost[mark].append(name)
        if everything or mark or name in CONTROLS:
            old, new, gain = (span(rows, f) for f in FIELDS)
            lines.append(
                f"{name:30} {old[0]:10.1f}-{old[1]:<10.1f}"
                f"{new[0]:10.1f}-{new[1]:<10.1f}{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
            )
    return lines, lost


# The first table of the study, from the shape that people have most to the best case.
SPREAD = (
    ("500 stocks, 5 years of days", "500x1260"),
    ("500 stocks, a year of days", "500x252"),
    ("3,331 series of 143 weeks", "3331x143"),
    ("1,000 groups of 10 rows", "1000x10"),
    ("10,000 customers, about 10 rows", "10000xabout10"),
    ("10 groups of 1,000 rows", "10x1000"),
    ("10 groups of 20,000 rows", "10x20000"),
    ("3 groups of 20 rows", "3x20"),
)


def table(runs):
    """The range of the medians of all runs for one column, three columns and a time window."""
    lines = [
        "| Groups and rows | pandas 3.1.2, one column | New | One column | Three columns | 30 days |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for words, size in SPREAD:
        old, new = (
            sum(r[f] * r["units"] for r in runs[f"mean-{size}-groups"]) / 1e6
            for f in FIELDS[:2]
        )
        count = len(runs[f"mean-{size}-groups"])
        gains = [
            "{:.2f} to {:.2f}".format(*span(runs[name], FIELDS[2]))
            if name in runs
            else "–"
            for name in (f"{call}-{size}-groups" for call in ("mean", "mean3", "days"))
        ]
        times = f"{old / count:.2f} ms | {new / count:.2f} ms"
        lines.append(f"| {words} | {times} | {' | '.join(gains)} |")
    return lines


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    p.add_argument("--table", action="store_true", help="the study's first table")
    a = p.parse_args()
    found = list(sessions())
    runs = read(found, REVISION)
    if a.table:
        print("\n".join(table(runs)))
    lines, lost = report(runs, a.show)
    print("\n".join(lines))
    print(
        f"pandas windows at {REVISION}: {sum(map(len, runs.values()))} runs of 30 paired blocks, "
        f"{len(runs)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    for name in PRIMARY:
        rows = runs[name]
        low = min(r["bootstrap_95"][0] for r in rows)
        gain = span(rows, "median_speedup")
        print(
            f"primary {name}: {gain[0]:.2f}-{gain[1]:.2f}, lowest 95% bound {low:.2f}"
        )
        require(low > 3, f"primary comparison {name}: {low}")
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")


if __name__ == "__main__":
    main()
