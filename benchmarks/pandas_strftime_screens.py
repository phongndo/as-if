"""What pandas-strftime-plan.md says of the exploratory runs, from their kept output.

The runs led to the plan and are not evidence. The archive has the output of each as it was, but
for paths of the machine.
"""

import re
import tarfile
from pathlib import Path
from statistics import median

from pages import says
from pandas_strftime_cells import EXPECTED, FORMATS, LARGE, ONCE, SOME, title
from pandas_strftime_evidence import slower
from record import require

ARCHIVE = Path(__file__).with_name("evidence") / "pandas-strftime-screens.tar.gz"
PLAN = "benchmarks/pandas-strftime-plan.md"
OLD = re.compile(
    r"^(CONTROL )?(.+): main \d+, changed \d+ \(([\d.]+)x\)$", re.MULTILINE
)
COLUMN = re.compile(
    r"^(.+), ([\d,]+) rows, ([\d,]+) filled: .*\(c\) .*?\(([\d.]+)x\), repaired .*?\(([\d.]+)x\)",
    re.MULTILINE,
)
RUN = re.compile(
    r"^pandas-(.+)-stock-vs-(pass|pass-alt)-s(\d+) ([\d.]+) → ([\d.]+) ns/unit ([\d.]+)x",
    re.MULTILINE,
)


def read(path=ARCHIVE):
    with tarfile.open(path) as source:
        results = {}
        for item in source:
            key = Path(item.name).stem
            if not item.isfile() or key in results:
                raise ValueError(f"{path}: unexpected screen {item.name}")
            member = source.extractfile(item)
            if member is None:
                raise ValueError(f"{path}: unreadable screen {item.name}")
            with member:
                results[key] = member.read().decode()
        return results


def span(values, places=None):
    """The lowest and the highest, as the plan writes them."""
    low, high = (
        f"{x:.{places}f}" if places is not None else f"{x:g}"
        for x in (min(values), max(values))
    )
    return low if low == high else f"{low} to {high}"


def seeds(found):
    """The parts of an output, one for each seed."""
    return re.split(r"^pandas 3.*$", found, flags=re.MULTILINE)[1:]


def first_screens(first, more):
    """Version (c) against main, with three seeds and then with three others."""
    values = [
        (what, float(x)) for control, what, x in OLD.findall(first) if not control
    ]
    low = sorted(((x, what) for what, x in values if x < 0.95), reverse=True)
    require(len(low) == 2, "low values")
    require(
        all("%Y-%m, " in what and "100,000 rows" in what for _, what in low), "format"
    )
    yield f"Of {len(values)} values from the first three seeds, two were below 0.95"
    yield f"at {low[1][0]} (seed 29, ten years) and at {low[0][0]} (seed 11, one year)"
    for (x, what), seed in zip(low, (0, 1), strict=True):
        require(
            f"{what}: " in seeds(first)[seed] and f"({x:.2f}x)" in seeds(first)[seed],
            "seed",
        )
    others = [(bool(c), float(x)) for c, _, x in OLD.findall(more)]
    require(min(x for control, x in others if not control) >= 0.95, "a third low value")
    controls = [x for control, x in others if control]
    yield f"a control of the wheel's method against its own copy gave {span(controls, 2)}"


def primaries(first, more, rehearsal):
    """The gains that the limits of the plan are taken from."""
    for name, limit in (("day", 8), ("month", 23), ("clock", 15)):
        want = f"{FORMATS[name]}, random, 100,000 rows"
        some = [float(x) for _, what, x in OLD.findall(first + more) if what == want]
        require(len(some) == 6 and 2 * limit <= min(some), f"{name}: limit")
        yield f"| `{FORMATS[name]}` | {span(some, 1)} | {limit} |"
    some = [
        float(r[5]) for r in RUN.findall(rehearsal) if r[0] == f"label-groupby-{LARGE}"
    ]
    require(len(some) == 3 and 2 * 20 <= min(some), "groupby: limit")
    yield f"| A sum for each `%b %Y` | {span(some, 1)} | 20 |"


def missing(found):
    """Mostly missing columns with (c) and with the changed limit."""
    rows = COLUMN.findall(found)
    require(len(rows) == 3 * 20, "columns")
    c, new = {}, {}
    for form, size, full, old, now in rows:
        c.setdefault((form, size, full), []).append(float(old))
        new.setdefault((form, size, full), []).append(float(now))
    day = FORMATS["day"]
    one, percent = c[day, "1,000", "1"], c[day, "100,000", "1,000"]
    yield f"(c) was at {span(one, 2)} with one date in 1,000 rows and at {span(percent, 2)} with 1,000 dates in 100,000"
    lowest = min((x, key) for key, some in new.items() for x in some)
    require(lowest[0] >= 0.95 and lowest[1] == (day, "4,000", "1,000"), "lowest value")
    yield f"Its lowest value, {lowest[0]}, was with exactly a quarter filled"
    yield f"1,000 rows that are all missing had been at {span(new[day, '1,000', '0'], 2)}"
    iso = FORMATS["iso"], "1,000", "1,000"
    yield f"`%Y-%m-%d` with 1,000 rows was at {span(new[iso], 2)}, and with (c) at {span(c[iso], 2)}"


def rehearsal(first, second):
    """The patch as it was on 2026-12-24 at 13:06, in both arrangements."""
    runs = {}
    for name, arm, seed, old, new, x in RUN.findall(first + second):
        require((arm, seed) not in runs.setdefault(name, {}), "a run twice")
        runs[name][arm, seed] = float(old), float(new), float(x)

    def gains(name, *arms):
        return [x for (arm, _), (_, _, x) in runs[name].items() if arm in arms]

    (days,), (short,) = (
        {EXPECTED[cell] for cell in some} for some in (ONCE, set(EXPECTED) - set(ONCE))
    )
    yield f"**Each day once, floor {days:.2f}.**"
    yield f"**1,000 rows, all or 99% missing, floor {short:.2f}.**"
    for cell in EXPECTED:
        some = runs[title(cell)]
        require(len(some) == 6, "runs of an expected loss")
        takes, more = (
            median(f(old, new) for old, new, _ in some.values()) * cell[2] / 1000
            for f in (lambda old, _: old, lambda old, new: new - old)
        )
        both = (
            span(gains(title(cell), "pass"), 3),
            span(gains(title(cell), "pass-alt"), 3),
        )
        yield f"| `{title(cell)}` | {' | '.join(both)} | {takes:,.0f} µs | {more:.0f} µs |"
    once = [
        (cell[2], *run) for cell in ONCE for run in runs[title(cell)].values()
    ]  # each day once
    more = [(new - old) * rows / 1e6 for rows, old, new, _ in once if rows == SOME]
    yield f"they were slower {slower([x for *_, x in once], more)}"
    few = gains("day-none-1000", "pass") + gains("day-few-1000", "pass")
    yield f"until the rehearsal showed {span(few, 3)}"
    yield f"`%Y-%m-%d` was at {span(gains('iso-random-1000', 'pass'), 2)} again"
    yield f"and fell to between {min(gains('day-none-1000', 'pass'))} and {max(gains('day-none-1000', 'pass'))}"
    half = sorted(gains("day-half-2000", "pass", "pass-alt"))
    require(half[0] < 0.95 <= half[1], "values of half a column")
    require(
        runs["day-half-2000"]["pass-alt", "11"][2] == half[0], "seed of the low value"
    )
    yield f"at {half[0]} for seed 11, and at {span(half[1:], 3)} in the five other runs"
    for name, some in runs.items():  # nothing else was below
        low = [x for _, _, x in some.values() if x < 0.95]
        require(not low or name in map(title, EXPECTED), name)


def statements(found):
    yield from primaries(found["first-seeds"], found["more-seeds"], found["rehearsal"])
    yield from first_screens(found["first-seeds"], found["more-seeds"])
    yield from missing(found["missing"])
    yield from rehearsal(found["rehearsal"], found["second-arrangement"])


def main():
    said = list(statements(read()))
    print(*said, sep="\n")
    says(PLAN, said)


if __name__ == "__main__":
    main()
