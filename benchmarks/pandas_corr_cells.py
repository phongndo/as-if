"""The comparisons of pandas-corr-plan.md and their parts. Needs no pandas, so the reader can use it."""

SEEDS = (11, 29, 47)
MASKS = ("none", "first", "some", "dates", "starts", "gaps1", "gaps20")
KINDS = (*MASKS, "late", "middle")
FEW = ("none", "first", "gaps1")
# corr on tables that gain nothing. They are also compared with the wheel's source, built
# here (again), and that with the wheel: is a loss ours, or does it come with the build?
NEAR = (
    (10, 2, "none"),
    *((100000, 5, mask) for mask in KINDS[2:]),
    (1000, 10, "some"),
    (1000, 10, "starts"),
    (300, 10, "starts"),
)


def cells():
    """(method, rows, columns, missing values, baseline)."""
    some = ("none", "first", "starts", "gaps1")
    for rows, columns, masks in (
        (2520, 100, MASKS),
        (10000, 100, some[1:]),
        (504, 500, some[1:3]),
        (100000, 20, some),
        (100000, 5, KINDS),
        # Narrow and small tables, which keep the loop over one pair, and some above the limit
        (10, 2, ("none",)),
        *((100000, columns, FEW) for columns in (1, 2, 3, 4)),
        (210, 4, ("none",)),
        (1700, 4, ("first",)),
        (150, 5, ("none",)),
        (1100, 5, ("first",)),
        (300, 10, ("first", "starts")),
        (500, 16, ("first", "starts", "gaps1")),
    ):
        for mask in masks:
            yield "corr", rows, columns, mask, "stock"
    for columns in (1, 2, 3, 4):
        for mask in FEW:
            yield "spearman", 10000, columns, mask, "stock"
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
    for table in NEAR:
        yield "corr", *table, "again"


def new_code(cell):
    """Whether the call reaches the new functions. The driver finds out and must agree."""
    method, rows, columns, mask, _ = cell
    if method == "spearman":
        return True
    if method == "cov" and mask == "none":  # pandas calls np.cov
        return False
    return columns >= 16 and rows * columns * (columns + 1) // 2 >= 65536


def baseline(cell, arm):
    """again has two places, and an arm is compared with the one of its own place.
    record.py ends the name of a table at the last hyphen, so the arm's name has none."""
    return cell[4] + "_alt" * (cell[4] == "again" and arm.endswith("-alt"))


def modules(arm):
    """The files that a comparison with this arm loads: the wheel, its source built here at
    the arm's place, and for the new code the module beside it. Tables that do not reach
    the new code run the second file in both arms."""
    place = "-alt" * arm.endswith("-alt")
    new = [f"corr-{arm}"] if arm.startswith("pass") else []
    return ["algos-stock", f"algos-again{place}", *new]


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


def blocks(some):
    """The cells in order, cut into blocks of about 25 seconds."""
    found, used = [[]], 0.0
    for cell in some:
        if found[-1] and used + seconds(cell) > 25:
            found.append([])
            used = 0.0
        found[-1].append(cell)
        used += seconds(cell)
    return found


def plan(part=None):
    """Second arms with their cells: those of one part, or all."""
    every = list(cells())
    build = [("corr", *table, "stock") for table in NEAR]
    whole = [
        ("pass", every),
        ("pass-alt", every),
        ("again", build),
        ("again-alt", build),
    ]
    if part is None:
        return whole
    return [[(arm, block)] for arm, some in whole for block in blocks(some)][part]


PARTS = sum(len(blocks(some)) for _, some in plan())
