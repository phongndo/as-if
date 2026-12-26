"""Replay the sessions of pandas-dates-plan.md and its decisions. See docs/pandas-dates.md."""

import argparse
import re
from collections import defaultdict
from pathlib import Path

from pages import says
from pandas_dates_cells import (
    EXPECTED,
    PARTS,
    REFUSED,
    SEEDS,
    baseline,
    modules,
    plan,
    title,
)
from parts import load_parts
from record import require

ROOT = Path(__file__).with_name("evidence")
PAGE = "docs/pandas-dates.md"
LINE = re.compile(  # of the output of pandas_dates.py --today
    r"^(%.+?)(?: plain,| (repeated),(?= to_datetime:)|,(?= the same times)) (.+): ([\d.]+) ns"
    r"(?:, equal)?(?:, (\d+ of \d+) odd strings differ)?$",
    re.MULTILINE,
)
CPUS = (11, 14)
REVISION = "b95ae63641b6c2f33d6d816c34f6897abad6dc9a"
LAYOUTS = 2 * len(SEEDS)
LOSS = 0.95
FLOOR = 0.85  # for the comparisons in EXPECTED, in every single run
PRIMARY = ("ampm-plain-20000", "europe-plain-20000", "date-plain-20000")
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for candidate, base, some in todo:
        name = baseline(base, candidate)
        for seed in SEEDS:
            for cell in some:
                key = f"pandas-{title(cell)}-{name}-vs-{candidate}-s{seed}"
                yield key, (title(cell), base), seed


def judge(cell, rows):
    """The verdict on a comparison (name, baseline), or nothing if no run lost."""
    name, base = cell
    gains = [r["median_speedup"] for r in rows]
    lost = [g < LOSS for g in gains]
    if not any(lost):
        return ""
    # The wheel comes from another build, so a loss against it is shown but decides nothing.
    if base == "stock":
        return "slower than the wheel"
    if name.split("-")[1] in EXPECTED:
        return "BLOCKS" if min(gains) < FLOOR else "expected loss"
    # One of the six runs of a session: where a module is loaded, not what it does.
    if all(sum(lost[i : i + LAYOUTS]) < 2 for i in range(0, len(lost), LAYOUTS)):
        return "accident"
    return "BLOCKS"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"pandas-dates-{cpu}.tar.gz")
        yield cpu, parts, len(excluded)


def read(found, revision):
    """The runs of each comparison, session after session."""
    outputs, seen, rows = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first, libraries = parts[0], {}
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            for field in ("artifacts", "packages"):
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
            used = []
            for path, entry in m["libraries"].items():
                name = re.fullmatch(r".*/([a-z-]+)-s(\d+)\.so", path)
                if name is None:
                    raise ValueError(f"unexpected module {path}")
                used.append((name[1], int(name[2])))
                want_sha = m["artifacts"].get(f"build/pandas-dates/{name[1]}.so")
                require(entry["sha256"] == want_sha, f"{path} is not that of the build")
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
            ((arm, _, _),) = todo
            files = sorted((name, seed) for name in modules(arm) for seed in SEEDS)
            require(sorted(used) == files, "modules of the part")
        seen.append((first["artifacts"], first["packages"], libraries))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    count = LAYOUTS * len(found)
    require(all(len(r) == count for r in rows.values()), "runs per comparison")
    return rows


def report(runs, everything=False):
    """A line for each loss, or for every comparison; and the losses."""
    lines, lost = [], defaultdict(list)
    for (name, base), rows in runs.items():
        mark = judge((name, base), rows)
        if mark:
            lost[mark].append((name, base))
        if everything or mark:
            old, new, gain = (span(rows, f) for f in FIELDS)
            lines.append(
                f"{name:22} {base:5} {old[0]:10.1f}-{old[1]:<10.1f}"
                f"{new[0]:10.1f}-{new[1]:<10.1f}{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
            )
    old_way = {f"{form}-{shape}" for form, shape in REFUSED}
    for base in ("again", "stock"):
        slowest = min(
            (span(rows, "median_speedup")[0], name)
            for (name, b), rows in runs.items()
            if b == base and name.rpartition("-")[0] in old_way
        )
        lines.append(f"slowest run without a gain to make, against {base}: {slowest}")
    return lines, lost


def today(text):
    """What the page says of the ways that a user has today, from the output of two runs."""
    require("OTHER VALUES" not in text, "a way gave other values")
    times, odd = defaultdict(lambda: defaultdict(list)), defaultdict(dict)
    for form, shape, way, ns, differ in LINE.findall(text):
        way += shape and ", only 365 different strings"
        times[way][form].append(float(ns))
        odd[way][differ] = None

    def cell(some):
        low, high = (f"{f(some):,.0f}" if some else "" for f in (min, max))
        return low if low == high else f"{low} to {high}"

    forms = list(times["to_datetime"])
    for way, some in times.items():
        require(all(len(ns) == 2 for ns in some.values()), f"{way}: two runs")
        cells = [cell(some.get(form)) for form in forms]
        yield f"| {' | '.join([way, *cells, ', '.join(filter(None, odd[way]))])} |"
    arrow, patch = (
        cell([ns for form in forms[:3] for ns in times[way][form]])
        for way in ("pyarrow.compute.strptime", "to_datetime with the patch")
    )
    yield f"{arrow} ns a string against {patch}"
    for gain in re.findall(
        r"^(?:all|four) columns: (.+ ms), equal$", text, re.MULTILINE
    ):
        yield f"from {gain}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    found = list(sessions())
    runs = read(found, REVISION)
    lines, lost = report(runs, a.show)
    print("\n".join(lines))
    print(
        f"pandas dates at {REVISION}: {sum(map(len, runs.values()))} runs of 30 paired blocks, "
        f"{len(runs)} comparisons, {len(lost['accident'])} accidents, {len(lost['BLOCKS'])} blocking, "
        f"{len(lost['expected loss'])} expected losses, {len(lost['slower than the wheel'])} slower than the wheel, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    for name in PRIMARY:
        for base in ("stock", "again"):
            rows = runs[name, base]
            low = min(r["bootstrap_95"][0] for r in rows)
            gain = span(rows, "median_speedup")
            print(
                f"primary {name} against {base}: {gain[0]:.2f}-{gain[1]:.2f}, lowest 95% bound {low:.2f}"
            )
            require(low > 3, f"primary comparison {name}: {low}")
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")
    ways = list(today((ROOT / "pandas-dates-today.txt").read_text()))
    print(*ways, sep="\n")
    says(PAGE, ways)


if __name__ == "__main__":
    main()
