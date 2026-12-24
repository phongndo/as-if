"""The comparisons of pandas-windows-plan.md and their parts. Needs no pandas, so the reader can use it."""

SEEDS = (11, 29, 47)
CALLS = ("mean", "mean3", "left", "max", "days", "expanding", "ewm")
# groups, rows in each, calls. A minus stands for sizes drawn around that number. The large
# tables have few calls, because quiet time is scarce. Every small one has all of them:
# little can be gained there, so a loss would show there first.
TABLES = (
    (500, 1260, ("mean", "mean3", "days")),
    (3331, 143, ("mean", "days")),
    (10000, -10, ("mean",)),
    (500, 252, CALLS),
    (1000, 10, ("mean", "mean3", "days")),
    (10, 20000, ("mean", "days")),
    (51, 62, CALLS),
    (10, 1000, CALLS),
    (3, 20, CALLS),
    (1, 5, CALLS),
    (1, 1000, CALLS),
    (2, 1, CALLS),
    (50, 1, CALLS),
)
# The same rows in another order, other keys, and calls that keep the old function
OTHERS = (
    ("mean", 500, 1260, "dates"),
    ("mean", 500, 252, "mixed"),
    ("days", 500, 252, "dates"),
    ("mean", 500, 252, "names"),
    ("mean", 500, 252, "category"),
    ("mean", 51, 62, "category"),
    ("own", 51, 62, "groups"),
    ("days", 51, 62, "falling"),
    ("alone", 51, 62, "groups"),
    # pandas' own functions on both sides, on the largest table, after a loss there
    ("same", 500, 1260, "groups"),
    # The times are the index of the table. Windows of rows do not use them, but the new
    # function looks whether there are enough.
    ("mean", 1000, 10, "clock"),
    ("mean", 10000, -10, "clock"),
    ("mean", 500, 252, "clock"),
    ("mean", 3, 20, "clock"),
)
# Two processes for each comparison: nothing is compiled, so there are no two places for a loop.
ARMS = ("pass", "repeat")


def cells():
    """(call, groups, rows in each, order of the rows)."""
    for groups, rows, calls in TABLES:
        for call in calls:
            yield call, groups, rows, "groups"
    yield from OTHERS


def path(cell):
    """Which code a comparison runs: the new functions, pandas' own loop over groups, or
    neither function: without groups, or with the new functions turned off."""
    return {"own": "old", "alone": "none", "same": "none"}.get(cell[0], "new")


def title(cell):
    call, groups, rows, order = cell
    size = f"about{-rows}" if rows < 0 else str(rows)
    return f"{call}-{groups}x{size}-{order}"


def seconds(cell):
    """About how long a cell takes with all seeds, from the screens. It only sets the parts."""
    call, groups, rows, _ = cell
    cost = {"mean3": 3, "days": 2, "same": 2, "alone": 0}.get(call, 1)
    old = 150e-6 + cost * (groups * 7e-6 + groups * abs(rows) * 25e-9)
    new = 150e-6 + cost * (groups * 1e-6 + groups * abs(rows) * 20e-9)
    return 0.2 + 3 * 35 * (old + new) * max(1, 8e-4 / new)


def blocks(some):
    """The cells in order, cut into blocks of at most 28 seconds."""
    found, used = [[]], 0.0
    for cell in some:
        if found[-1] and used + seconds(cell) > 28:
            found.append([])
            used = 0.0
        found[-1].append(cell)
        used += seconds(cell)
    return found


def plan(part=None):
    """Second arms with their cells: those of one part, or all."""
    every = list(cells())
    if part is None:
        return [(arm, every) for arm in ARMS]
    return [[(arm, block)] for arm in ARMS for block in blocks(every)][part]


PARTS = len(ARMS) * len(blocks(list(cells())))
