"""Replay the sessions of pandas-strftime-plan.md and its decisions. See docs/pandas-strftime.md."""

import argparse
import re
import shutil
import subprocess
from collections import defaultdict
from pathlib import Path
from statistics import median

from pages import says
from pandas_strftime_cells import (
    EXPECTED,
    FORMATS,
    HOSTS,
    LIMIT,
    ONCE,
    PARTS,
    SEEDS,
    SOME,
    cells,
    count,
    kept,
    mapped,
    plan,
    title,
)
from parts import load_parts
from record import require
from trial import digest

ROOT = Path(__file__).with_name("evidence")
PAGE = "docs/pandas-strftime.md"
BUILD = "build/pandas-strftime"
SOURCES = tuple(
    f"benchmarks/pandas/{name}" for name in ("build_strftime.sh", "strftime.patch")
)
# The comparisons and the floors of the expected losses, which no session may move
COMPARISONS = "benchmarks/pandas_strftime_cells.py"
CELLS = "416ce3dc0118bda0b4b963fd2fe6566981fbc9ba60c2d88f4bcb25fd69d23bbf"
CPUS = (11, 14)
REVISION = "274661fc2f4a256bf5aa9277f719d5683b23f6f0"
LAYOUTS = len(HOSTS) * len(SEEDS)
OLD = "dt.strftime"
LOSS = 0.95
SMALL = (
    0.98  # a kept comparison whose median over all runs is below is named on the page
)
# The primary comparisons and the gain that each must exceed. The plan has the reasons.
PRIMARY = {
    "day-random-100000": 8,
    "month-random-100000": 23,
    "clock-random-100000": 15,
    "label-groupby-100000": 20,
}
PACKAGES = {
    "numpy": "2.5.5",
    "pandas": "3.2.0.dev0+984.gda086f8",
    "pyarrow": "27.0.0",
    "tzdata": "2026.6",
    "strings": "pyarrow",
}
# The files that build_strftime.sh writes: the wheel, its loop over the values, and the
# hashes of all files of both arms
FILES = {
    "stock.files": "1ffdb43193b1cbb9b3f01e05edbb8c8ffaa4084a77f641dce4d49c011f00def3",
    "pass.files": "415f5610b37754e3c22fe7f9c5f1be47f46c9de2f53f2b85f752482235353a14",
    "tslib.so": "c5ebcc308954a577fb5ef311217acbc8c58c382ee1ad8b14f6864815b330fb7b",
    "pandas-3.2.0.dev0+984.gda086f8-cp314-cp314-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl": "ab723f79f4cd0e390a0e4c113bda10ef59d9dd01a38dfc58b4d0b382369f7b37",
}
# One hash for the columns and the wheel's texts of all comparisons and seeds. The driver computes
# it with --inputs, without timing anything.
INPUTS = "5a052c91db1c564808bc5b7670e8eae8800b0ac2e60b8a925226040c7fc690ad"
PYTHON = "3.14.6"
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
SHOWN = [FORMATS[name] for name in ("day", "month", "name", "weekday", "clock")]
LINE = re.compile(  # of the output of pandas_strftime.py --today
    rf"^({'|'.join(map(re.escape, SHOWN))}), (.+): ([\d.]+) ns, equal$", re.MULTILINE
)
KEPT = {title(cell) for cell in kept()}
LOSING = {title(cell): floor for cell, floor in EXPECTED.items()}  # in every single run


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for arm, some in todo:
        for seed in SEEDS:
            for cell in some:
                yield f"pandas-{title(cell)}-stock-vs-{arm}-s{seed}", cell, seed


def judge(name, rows):
    """The verdict on a comparison, or nothing if no run lost. The rows are session after session."""
    if name in LOSING:
        low = min(r["median_speedup"] for r in rows)
        return "BLOCKS" if low < LOSING[name] else "expected loss"
    lost = [r["median_speedup"] < LOSS for r in rows]
    if not any(lost):
        return ""
    if all(sum(lost[i : i + LAYOUTS]) < 2 for i in range(0, len(lost), LAYOUTS)):
        return "accident"
    return "BLOCKS"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def tries(excluded):
    """How many tries were excluded for their host. None of them may be missing in the list."""
    turns = defaultdict(list)
    for r in excluded:
        turns[r["part"]].append(r["try"])
    for part, some in turns.items():
        require(part in range(PARTS), f"part {part} is not in the plan")
        require(some == list(range(len(some))), f"part {part}: a try is missing")
    return len(excluded)


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"pandas-strftime-{cpu}.tar.gz")
        yield cpu, parts, tries(excluded)


def one_part(m, todo):
    """What a single part must show: the planned runs, on the files of the build."""
    ((arm, some),) = todo
    require(m["host"] == HOSTS[arm], "pandas comes from the other arm")
    want = list(schedule(todo))
    require(list(m["runs"]) == [key for key, _, _ in want], "runs or order")
    for key, cell, seed in want:
        s = m["runs"][key]
        require(s["seed"] == seed, f"{key}: seed")
        require(s["units"] == cell[2] and s["columns"] == count(cell), f"{key}: size")
        blocks = s["page_faults"]
        require(sorted(blocks) == sorted(("stock", arm)), f"{key}: page faults")
        require(all(len(b) == 30 for b in blocks.values()), f"{key}: page faults")
        yield key, cell
    finds = sorted(title(cell) for cell in some if mapped(cell))
    require(m["mapped"] == finds, "comparisons in which the patch finds equal dates")
    copies = {f"{BUILD}/fresh/tslib-s{seed}.so" for seed in SEEDS}
    require(set(m["libraries"]) == copies, "one copy of the loop per seed")
    for path, entry in m["libraries"].items():
        built = m["artifacts"][f"{BUILD}/tslib.so"]
        require(entry["sha256"] == built, f"{path} is not that of the wheel")


def times(found):
    """Require that the parts ran in order, one after the other, and so did the sessions."""
    require([cpu for cpu, _, _ in found] == list(CPUS), "sessions or their order")
    before = ""
    for cpu, parts, _ in found:
        for i, m in enumerate(parts):
            start, end = m["utc_start"], m["utc_end"]
            require(before <= start <= end, f"CPU {cpu}, part {i}: order of the times")
            before = end


def pairs(rows):
    """Require the same columns in all runs of a comparison with one seed, and all seeds alike."""
    for name, some in rows.items():
        inputs = defaultdict(list)
        for s in some:
            inputs[s["seed"]].append((s["input_sha256"], s["output_sha256"]))
        require(sorted(inputs) == sorted(SEEDS), f"{name}: seeds")
        require(len({len(v) for v in inputs.values()}) == 1, f"{name}: seeds")
        require(all(len(set(v)) == 1 for v in inputs.values()), f"{name}: columns")


def inputs(rows):
    """The hash that --inputs of the driver prints for the same columns and texts."""
    lines = []
    for name in map(title, cells()):
        held = {s["seed"]: (s["input_sha256"], s["output_sha256"]) for s in rows[name]}
        lines += [f"{name} {seed} {' '.join(held[seed])}" for seed in SEEDS]
    return digest("\n".join(lines).encode())


def read(found, revision):
    """The runs of each comparison, session after session, and the hashes of the build."""
    require(re.fullmatch("[0-9a-f]{40}", revision), "the revision is not a whole one")
    times(found)
    seen, rows = [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first = parts[0]
        for name, wanted in PACKAGES.items():
            require(first["packages"].get(name) == wanted, f"another {name}")
        require(first["packages"]["python"].split()[0] == PYTHON, "another Python")
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"] == revision, "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            for field in ("artifacts", "packages"):
                require(m[field] == first[field], f"parts differ in {field}")
            for key, cell in one_part(m, plan(i)):
                rows[title(cell)].append(m["runs"][key])
        seen.append((first["artifacts"], first["packages"]))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    require(all(len(r) == LAYOUTS * len(found) for r in rows.values()), "runs")
    pairs(rows)
    require(inputs(rows) == INPUTS, "other columns or texts than those of the plan")
    return rows, seen[0][0]


def built(artifacts, root):
    """Require the files that the plan names, and that the committed sources made them."""
    for name, sha in FILES.items():
        require(artifacts.get(f"{BUILD}/{name}") == sha, f"another {name}")
    for name in SOURCES:
        now = digest((root / name).read_bytes())
        require(artifacts.get(name) == now, f"{name} is not what was timed")
    require(len(artifacts) == len(FILES) + len(SOURCES), "other files in the stamp")


def held(revision, name, root):
    """A file as it was at a revision, or None if the history is not here, as in CI."""

    def jj(*words):
        words = "jj", "--ignore-working-copy", *words
        return subprocess.run(words, cwd=root, capture_output=True, check=False)

    if not shutil.which("jj"):
        return None
    known = jj("log", "--no-graph", "-r", revision, "-T", "commit_id")
    if known.stdout.decode() != revision:
        return None
    file = jj("file", "show", "-r", revision, name)
    require(file.returncode == 0, f"{name} is not in the timed revision")
    return file.stdout


def unmoved(revision, root, history=False):
    """Require the comparisons and floors that were set before the sessions.

    Where jj has the timed revision they must be the same there. CI does not have it, and
    tools/ci.py pins all that this program prints, on stderr too. So the line is the same with and
    without it, and only --history tells: it refuses a place that does not have the revision.
    """
    now = digest((root / COMPARISONS).read_bytes())
    require(now == CELLS, "other comparisons or floors than before the sessions")
    then = held(revision, COMPARISONS, root)
    if then is None:
        require(not history, "the timed revision is not here")
    else:
        same = digest(then) == CELLS
        require(same, "other comparisons or floors at the timed revision")
    return f"comparisons and floors as set before the sessions, SHA-256 {CELLS}"


def primaries(runs):
    """A line for each primary comparison, and those that miss their limit."""
    lines, missed = [], []
    for name, limit in PRIMARY.items():
        low = min(r["bootstrap_95"][0] for r in runs[name])
        gain = span(runs[name], "median_speedup")
        lines.append(
            f"primary {name}: {gain[0]:.2f}-{gain[1]:.2f}, "
            f"lowest 95% bound {low:.2f}, limit {limit}"
        )
        if not low > limit > 1:
            missed.append(name)
    return lines, missed


def report(runs, everything=False):
    """A line for each loss, or for every comparison; and the losses."""
    lines, lost = [], defaultdict(list)
    for name, rows in runs.items():
        mark = judge(name, rows)
        middle = median(r["median_speedup"] for r in rows)
        if not mark and name in KEPT and middle < SMALL:
            mark = "small loss"
        if mark:
            lost[mark].append(name)
        if everything or mark:
            before, after, gain = (span(rows, f) for f in FIELDS)
            lines.append(
                f"{name:22} {before[0]:10.1f}-{before[1]:<10.1f}"
                f"{after[0]:10.1f}-{after[1]:<10.1f}{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
            )
    return lines, lost


# The rows of the table on the page, and the comparisons that each takes together
ROWS = {
    "100,000 rows, `%b %d, %Y`": r"day-random-100000",
    "100,000 rows, `%B %Y`": r"month-random-100000",
    "100,000 rows, `%I:%M %p`": r"clock-random-100000",
    "100,000 rows, a sum for each `%b %Y` with `groupby`": r"label-groupby-.*",
    "20,000 rows and five columns, `to_csv` with `%d-%b-%Y`": r"bank-csv-.*",
    "10,000 rows, five formats that show a day or less": r"(bank|week|label|name|weekday)-random-10000",
    "10,000 rows, `%b %d, %Y`, one year, 500 days, a tenth missing, or US time": r"day-(year|shops|missing|eastern)-10000",
    "1,000 rows, `%B %Y`, `%A`, or all at midnight with `%I:%M %p`": r"(month|weekday)-random-1000|clock-shops-1000",
    "1,000 rows, `%b %d, %Y`, one year": r"day-year-1000",
    "1,000 rows, `%b %d, %Y`, ten years": r"day-random-1000",
    "Fewer than 1,000 rows": r"(day|clock)-random-(1|10|100|999)",
    "Date and time in one format": r"(mixed|ctime)-.*",
    "Formats without a name": r"iso.*",
    "Each day once, all rows or a quarter, a third or half of them filled": r"day-(daily|half|third|quarter)-.*",
    "1,000 rows, each minute once": r"clock-minutes-1000",
    "1,000 rows, all or 99% of them missing": r"day-(few|none)-1000",
    "Nine tenths missing, and more rows with all or 99% missing": r"day-tenth-.*|day-(few|none)-10{4,}",
}


def table(runs):
    """The rows of the table on the page. Each comparison is in one of them."""
    left = dict(runs)
    for label, pattern in ROWS.items():
        names = [name for name in runs if re.fullmatch(pattern, name)]
        require(names, f"no comparison for {label}")
        some = [r for name in names for r in left.pop(name)]
        low, high = span(some, "median_speedup")
        yield f"| {label} | {low:.2f} to {high:.2f} |"
    require(not left, f"not in the table: {sorted(left)}")


def slower(ratios, more):
    """How much more time it takes: from the ratios old/new, and the milliseconds for 10,000 rows."""
    low, high = (max(0, round(100 * (1 / f(ratios) - 1))) for f in (max, min))
    share = f"{low} to {high}%" if low < high else f"{high}%"
    return f"by {share}, up to {max(0, *more):.1f} ms for 10,000 rows"


def slowest(runs):
    """What the page says of these columns in its first paragraph."""
    some = {cell: runs[title(cell)] for cell in ONCE}
    ratios = [r["median_speedup"] for rows in some.values() for r in rows]
    more = [
        (r["candidate_ns_per_unit"] - r["baseline_ns_per_unit"]) * cell[2] / 1e6
        for cell, rows in some.items()
        for r in rows
        if cell[2] == SOME
    ]
    text = (
        "With a day or a week in the format it is slower wherever each day occurs once"
    )
    return f"{text}, from 1,000 rows on: {slower(ratios, more)}."


def fastest(runs):
    """The gains, which the page gives beside the losses."""
    day, month, clock = (
        "{:.1f} to {:.1f}".format(
            *span(runs[f"{name}-random-100000"], "median_speedup")
        )
        for name in ("day", "month", "clock")
    )
    return (
        f"With 100,000 rows of ten years it is {day} times as fast for `{FORMATS['day']}`, "
        f"{month} for `{FORMATS['month']}` and {clock} for `{FORMATS['clock']}`"
    )


def short(runs):
    """What the page says of columns at the limit in which there is little to format or to share."""

    def more(*names):
        some = [
            (r["candidate_ns_per_unit"] - r["baseline_ns_per_unit"]) * LIMIT / 1000
            for name in names
            for r in runs[name]
        ]
        low, high = (max(0, round(f(some))) for f in (min, max))
        return f"{low} to {high} µs more" if low < high else f"{high} µs more"

    empty = more("day-few-1000", "day-none-1000")
    yield f"1,000 rows of which all or 99% are missing take {empty}"
    yield (
        "With a format of the time, 1,000 rows that each have another minute take "
        f"{more('clock-minutes-1000')}"
    )


def today(text):
    """What the page says of the ways that a user has today, from the output of two runs."""
    require("OTHER TEXTS" not in text, "a way gave other texts")
    times = defaultdict(lambda: defaultdict(list))
    for form, way, ns in LINE.findall(text):
        times[way][form].append(float(ns))

    def cell(some):
        low, high = (f"{f(some):,.0f}" if some else "" for f in (min, max))
        return low if low == high else f"{low} to {high}"

    old, new, names = OLD, f"{OLD} with the patch", "month_name, day_name and year"
    require({old, new, names} <= set(times), "a way is missing")
    for way, some in times.items():
        require(all(len(ns) == 2 for ns in some.values()), f"{way}: two runs")
        yield f"| {' | '.join([way, *(cell(some.get(form)) for form in SHOWN)])} |"
    require(all(set(times[way]) == set(SHOWN) for way in (old, new)), "formats")
    for form, name in (
        (FORMATS["name"], "month_name"),
        (FORMATS["weekday"], "day_name"),
    ):
        before, after, hand = (cell(times[way][form]) for way in (old, new, names))
        yield f"`{form}` takes {after} ns a row instead of {before}, but `{name}` takes {hand}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    p.add_argument(
        "--history", action="store_true", help="require the timed revision to be here"
    )
    a = p.parse_args()
    found = list(sessions())
    runs, artifacts = read(found, REVISION)
    built(artifacts, ROOT.parents[1])
    print(unmoved(REVISION, ROOT.parents[1], a.history))
    lines, lost = report(runs, a.show)
    print("\n".join(lines))
    print(
        f"pandas strftime at {REVISION}: {sum(map(len, runs.values()))} runs of 30 paired "
        f"blocks, {len(runs)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['small loss'])} small losses, "
        f"{len(lost['expected loss'])} expected losses, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    lines, missed = primaries(runs)
    print("\n".join(lines))
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")
    require(not missed, f"primary comparisons below their limit {missed}")
    rows = list(table(runs))
    print(*rows, sep="\n")
    weak = lost["accident"] + lost["small loss"] + lost["expected loss"]
    ways = list(today((ROOT / "pandas-strftime-today.txt").read_text()))
    print(*ways, sep="\n")
    first = [fastest(runs), slowest(runs), *short(runs)]
    print(*first, sep="\n")
    says(PAGE, [*rows, *ways, *first, *(f"`{name}`" for name in weak)])


if __name__ == "__main__":
    main()
