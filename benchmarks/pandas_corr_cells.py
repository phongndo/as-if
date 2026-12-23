"""The comparisons of pandas-corr-plan.md and their parts. Needs no pandas, so the reader can use it."""

SEEDS = (11, 29, 47)
MASKS = ("none", "first", "some", "dates", "starts", "gaps1", "gaps20")
KINDS = (*MASKS, "late")


def cells():
    """(method, rows, columns, missing values, baseline)."""
    some = ("none", "first", "starts", "gaps1")
    for rows, columns, masks in (
        (2520, 100, MASKS),
        (10000, 100, some[1:]),
        (504, 500, some[1:3]),
        (100000, 20, some),
        (100000, 5, KINDS),
    ):
        for mask in masks:
            yield "corr", rows, columns, mask, "stock"
    for mask in some:
        yield "cov", 2520, 100, mask, "stock"
    for mask in MASKS:
        yield "spearman", 252, 100, mask, "stock"
    for rows, columns in (
        (3, 3),
        (10, 5),
        (30, 5),
        (100, 10),
        (300, 30),
        (1000, 10),
        (20, 200),
    ):
        for mask in MASKS:
            yield "corr", rows, columns, mask, "stock"
            yield "spearman", rows, columns, mask, "stock"
    # The same source as the wheel, built here: the compiler is not the gain.
    for mask in ("first", "gaps1"):
        yield "corr", 2520, 100, mask, "again"
        yield "spearman", 252, 100, mask, "again"


def title(cell):
    method, rows, columns, mask, _ = cell
    return f"{method}-{rows}x{columns}-{mask}"


def seconds(cell):
    """About how long a cell takes with all seeds, from the screens. It only sets the parts."""
    method, rows, columns, mask, _ = cell
    ns = 2.0
    if method == "spearman":
        ns = {"none": 3.0, "first": 3.0, "some": 15.0}.get(mask, 60.0)
    return 0.3 + 140e-9 * ns * rows * columns * (columns + 1) / 2


def blocks():
    """The cells in order, cut into blocks of about 25 seconds."""
    found, used = [[]], 0.0
    for cell in cells():
        if found[-1] and used + seconds(cell) > 25:
            found.append([])
            used = 0.0
        found[-1].append(cell)
        used += seconds(cell)
    return found


CANDIDATES = ("pass", "pass-alt")
PARTS = len(CANDIDATES) * len(blocks())


def plan(part=None):
    """Placements with their cells: those of one part, or all."""
    if part is None:
        return [(c, list(cells())) for c in CANDIDATES]
    which, block = divmod(part, len(blocks()))
    return [(CANDIDATES[which], blocks()[block])]
