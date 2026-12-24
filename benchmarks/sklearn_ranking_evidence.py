"""Replay the sessions of sklearn-ranking-plan.md and its decisions. See docs/sklearn-ranking.md."""

import argparse
import hashlib
from collections import defaultdict
from pathlib import Path

from parts import load_parts
from record import require
from sklearn_ranking_cells import ARMS, PARTS, SEEDS, cells, path, plan, title

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "8a08760c78536cbfe1d2d9ff6b06e0e358ab3955"
RUNS = len(ARMS) * len(SEEDS)
# Each with the gain that the lower bounds of all its runs must pass
PRIMARY = {
    ("lrap-10000x10-ties", "stock"): 5,
    ("ndcg-10000x10-ties", "stock"): 5,
    ("importance-forest-100x10-program", "stock"): 1.5,
}
# The patch does not touch this metric, so both arms run the same code.
CONTROLS = {(title(c), c[4]) for c in cells() if path(c) == "none"}
# What made the timed files, as committed
SOURCES = {
    name: hashlib.sha256((ROOT.parents[1] / name).read_bytes()).hexdigest()
    for name in (
        f"benchmarks/sklearn_ranking/{file}"
        for file in (
            *("build.sh", "draft.py", "ranking.patch", "requirements.txt"),
            *("requirements-oldest.txt", "today.py"),
        )
    )
}
# The three copies of sklearn/metrics/_ranking.py: of release 1.10.0 (and of main at
# 7f59323fe242), with ranking.patch, and with the functions of draft pull request 34520
STOCK = "429b02c56965baa557ce14692df3e01cfa74aa5f726f6a58b90595577e2a4c7f"
BUILT = {
    "build/sklearn_ranking/ranking_stock.py": STOCK,
    "build/sklearn_ranking/ranking_pass.py": "612294e0e8938a53d7a126d7656aed02babe841325f8c1a1c7a26f31d1968a0a",
    "build/sklearn_ranking/ranking_draft.py": "1e10bba6dd24da190c26dd0f7f29f5bbbf4d86db0b44b16b75f5c1c899c4f8ec",
}
FILES = SOURCES | BUILT
PACKAGES = {"numpy": "2.5.5", "scipy": "1.18.1", "sklearn": "1.10.0"}
# numpy/_core/_multiarray_umath of that wheel, which sorts and adds
NUMPY = "46d343e3186e56112eb1ac0ada766c9f84e133f4a47a18bcb44969accf5c202b"
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for arm, some in todo:
        for seed in SEEDS:
            for cell in some:
                name, base = title(cell), cell[4]
                key = f"sklearn-{name}-{base}-vs-{arm}-s{seed}"
                yield key, (name, base), seed


def judge(cell, rows):
    """The verdict on a comparison, or nothing if no run lost. What a user writes today
    does not check its input, and may be faster."""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if cell in CONTROLS:
        return "control"
    if cell[1] == "user":
        return "user"
    if cell[0].endswith("-overflow"):
        return "expected"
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
        parts, excluded = load_parts(ROOT / f"sklearn-ranking-{cpu}.tar.gz")
        yield cpu, parts, len(excluded)


def read(found, revision):
    """The runs of each comparison, session after session."""
    outputs, seen, rows = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first = parts[0]
        require(set(first["artifacts"]) == set(FILES), "files")
        for name, sha in FILES.items():
            require(first["artifacts"][name] == sha, f"another {name}")
        for name, version in PACKAGES.items():
            require(first["packages"][name] == version, f"another {name}")
        compiled = [entry["sha256"] for entry in first["libraries"].values()]
        require(compiled == [NUMPY], "another NumPy")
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
                same = outputs.setdefault((cell[0], seed), pair) == pair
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
    for cell, rows in runs.items():
        mark = judge(cell, rows)
        if mark:
            lost[mark].append(cell)
        if everything or mark or cell in CONTROLS:
            old, new, gain = (span(rows, f) for f in FIELDS)
            lines.append(
                f"{cell[0]:26} {cell[1]:5} {old[0]:10.1f}-{old[1]:<10.1f}"
                f"{new[0]:10.1f}-{new[1]:<10.1f}{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
            )
    return lines, lost


# The tables of the study: the programs, then the primary size, and what is left on small
# and wide tables
PROGRAMS = (
    "importance-forest-100x10-program",
    "importance-500x10-program",
    "search-900x10-program",
)
SPREAD = "10000x10", "1000x100", "20x10", "8x10", "5x10", "1x10"
METRICS = "lrap", "ndcg", "dcg", "loss"


def table(runs):
    """The range of the medians of all runs, for the programs, and by size and metric."""
    lines = ["| Program | Gain |", "|---|---:|"]
    for name in PROGRAMS:
        gain = span(runs[name, "stock"], FIELDS[2])
        lines.append("| {} | {:.2f} to {:.2f} |".format(name, *gain))
    lines += [
        "",
        "| Rows x labels | " + " | ".join(METRICS) + " |",
        "|---|" + "---:|" * len(METRICS),
    ]
    for size in SPREAD:
        gains = [
            "{:.2f} to {:.2f}".format(
                *span(runs[f"{metric}-{size}-ties", "stock"], FIELDS[2])
            )
            for metric in METRICS
        ]
        lines.append(f"| {size.replace('x', ' x ')} | {' | '.join(gains)} |")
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
        f"scikit-learn ranking at {REVISION}: {sum(map(len, runs.values()))} runs of 30 paired blocks, "
        f"{len(runs)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['user'])} against users' lines, "
        f"{len(lost['expected'])} expected, "
        f"{len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    for cell, floor in PRIMARY.items():
        rows = runs[cell]
        low = min(r["bootstrap_95"][0] for r in rows)
        gain = span(rows, "median_speedup")
        print(
            f"primary {cell[0]}: {gain[0]:.2f}-{gain[1]:.2f}, lowest 95% bound {low:.2f}"
        )
        require(low > floor, f"primary comparison {cell[0]}: {low}")
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")


if __name__ == "__main__":
    main()
