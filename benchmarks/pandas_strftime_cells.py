"""The comparisons of pandas-strftime-plan.md and their parts. Needs no pandas, so the reader can use it."""

SEEDS = (11, 29, 47)
# The arm that pandas is imported from. The other one lends it the method that the patch changes.
HOSTS = {"pass": "stock", "pass-alt": "pass"}
FORMATS = {
    # show the day, or less
    "day": "%b %d, %Y",
    "bank": "%d-%b-%Y",
    "week": "%G-W%V",
    "month": "%B %Y",
    "label": "%b %Y",
    "name": "%B",
    "weekday": "%A",
    # shows the hour and the minute
    "clock": "%I:%M %p",
    # mix the date with the time, so the patch leaves them alone
    "mixed": "%d-%b-%y %I:%M:%S %p",
    "ctime": "%a %b %d %H:%M:%S %Y",
    # have no slow field, so the patch leaves them alone too
    "iso": "%Y-%m-%d",
    "iso_month": "%Y-%m",
    "iso_time": "%Y-%m-%d %H:%M:%S",
}
FAST = "iso", "iso_month", "iso_time"
MIXED = "mixed", "ctime"
LIMIT = 1000  # values that are not missing, and a quarter of the rows
LARGE, SOME = 100000, 10000
CHUNK = 20000  # to_csv formats so many rows of five columns at a time
# Columns in which every value is another day (or minute), by the part that is not missing
FILLED = {
    "daily": 1,
    "half": 0.5,
    "third": 0.33,
    "quarter": 0.25,
    "tenth": 0.1,
    "few": 0.01,
    "none": 0,
}
# Whole programs: a sum for each month, and a table of five columns written as CSV
PROGRAMS = "groupby", "csv"


def cells():
    """(format, shape of the column, rows)."""
    # What the patch is for
    for form in "day", "month", "clock":
        yield form, "random", LARGE
    yield "label", "groupby", LARGE
    yield "bank", "csv", CHUNK
    for form in "bank", "week", "label", "name", "weekday":
        yield form, "random", SOME
    for shape in "year", "shops", "missing", "eastern":
        yield "day", shape, SOME
    # The gain begins at the limit, and depends on how often a day occurs
    for form, shape in (
        ("day", "random"),
        ("day", "year"),
        ("month", "random"),
        ("weekday", "random"),
        ("clock", "shops"),
    ):
        yield form, shape, LIMIT
    yield from kept()


# Columns in which each day occurs once and of which the patch takes the values: at least a
# quarter of the rows is filled. It looks for equal days and finds none.
ONCE = tuple(
    ("day", shape, rows)
    for shape, sizes in (
        ("daily", (LIMIT, SOME)),
        ("half", (2 * LIMIT, SOME)),
        ("third", (3 * LIMIT + 100, SOME)),
        ("quarter", (4 * LIMIT, SOME)),
    )
    for rows in sizes
)
# These are expected to lose, each with the lowest ratio that a run may have. The plan has the
# reasons. The last two are so short that it shows when the patch looks at the format and counts
# the values.
EXPECTED = {
    **dict.fromkeys(ONCE, 0.93),
    ("day", "few", LIMIT): 0.90,
    ("day", "none", LIMIT): 0.90,
}


def kept():
    """Nothing can be gained here: the patch leaves the column alone, or finds no equal days."""
    for rows in 1, 10, 100, LIMIT - 1:
        yield "day", "random", rows
    yield "clock", "random", LIMIT - 1
    for form in MIXED:
        for rows in LIMIT, SOME:
            yield form, "random", rows
    for form in FAST:
        for rows in 1, LIMIT, LARGE:
            yield form, "random", rows
    yield "iso_month", "year", LARGE
    yield from ONCE
    for shape, sizes in (
        ("tenth", (LIMIT, SOME, LARGE)),
        ("few", (LIMIT, SOME, LARGE)),
        ("none", (LIMIT, LARGE)),
    ):
        for rows in sizes:
            yield "day", shape, rows
    yield "clock", "minutes", LIMIT


def filled(cell):
    """The number of values that are not missing. "missing" draws them, so there it is about that."""
    _, shape, rows = cell
    return int(rows * {"missing": 0.9, **FILLED}.get(shape, 1))


def mapped(cell):
    """Whether the patch looks for equal days, months, weekdays or minutes. The driver asks it."""
    form, _, rows = cell
    if form in FAST or form in MIXED:
        return False
    return filled(cell) >= max(LIMIT, rows / 4)


def title(cell):
    form, shape, rows = cell
    return f"{form}-{shape}-{rows}"


def old(cell):
    """About how many seconds one call takes without the patch, from the screens."""
    form, shape, rows = cell
    each = (
        85e-9 if form in FAST else {"mixed": 2.3e-6, "ctime": 2.6e-6}.get(form, 1.7e-6)
    )
    program = {"csv": 1.5e-6, "groupby": 5e-8}.get(shape, 0)
    return 25e-6 + filled(cell) * each + rows * (2e-8 + program)


def new(cell):
    """About how many seconds it takes with the patch, if that is less."""
    form, shape, rows = cell
    if not mapped(cell) or cell in kept():
        return old(cell)
    days = {"day": 3500, "bank": 3500, "clock": 1440, "week": 500}.get(form, 120)
    days = {"year": 365, "shops": 500}.get(shape, days)
    program = {"csv": 1.5e-6, "groupby": 5e-8}.get(shape, 0)
    return 50e-6 + min(days, filled(cell)) * 1.7e-6 + rows * (3e-8 + program)


def count(cell):
    """The number of different columns that take turns: 64 MiB with their texts, but at most 256.

    One column again and again would teach the processor its jumps, and it would stay in the
    cache. A call of 16 ms or more has 16 columns."""
    return min(256, (64 << 20) // (28 * cell[2]) + 1, max(16, int(0.25 / old(cell))))


LONGEST = 40  # seconds, by the estimate below


def seconds(cell):
    """About how long a comparison takes with all seeds. It only sets the parts."""
    turns = max(1, 7e-4 / min(old(cell), new(cell)))
    return 0.2 + 3 * (34 * turns * (old(cell) + new(cell)) + count(cell) * old(cell))


def blocks():
    """The cells in order, cut into blocks that fit into one part."""
    found, used = [[]], 0.0
    for cell in cells():
        if found[-1] and used + seconds(cell) > LONGEST:
            found.append([])
            used = 0.0
        found[-1].append(cell)
        used += seconds(cell)
    return found


def plan(part=None):
    """(arm, cells) for one part, or for all."""
    if part is None:
        return [(arm, list(cells())) for arm in HOSTS]
    return [[(arm, some)] for arm in HOSTS for some in blocks()][part]


PARTS = len(HOSTS) * len(blocks())
