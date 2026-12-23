"""The comparisons of rank-lines-plan.md and their parts. Needs no SciPy, so the reader can use it."""

SEEDS = (11, 29, 47)
PROGRAMS = ("effects-hpss", "decompose-hpss", "remove-stripe")


def cells():
    """(call, lines, length, axis, window, type, special value). Programs have no shape."""
    for name in PROGRAMS:
        yield name, 0, 0, 0, 0, "f4", "none"
    for kind in ("f4", "f8", "u1", "i2", "i8"):
        for axis in (0, 1):
            yield "median", 500, 500, axis, 31, kind, "none"
    for window in (21, 101):
        yield "median", 500, 500, 1, window, "f4", "none"
    for lines, length in ((1, 100000), (5000, 50), (10, 1000), (1, 10000)):
        yield "median", lines, length, 1, 31, "f4", "none"
    # Next to both limits of the new path, inside and outside.
    for lines, length in ((1, 1000), (1, 1024), (10, 100), (50, 22), (1, 999), (1, 22)):
        for special in ("none", "nan", "negzero"):
            yield "median", lines, length, 1, 21, "f8", special
    yield (
        "median",
        500,
        500,
        1,
        31,
        "f4",
        "nan",
    )  # looked at, then left to the old filter
    yield "median", 500, 500, 1, 31, "f4", "negzero"
    yield "median", 500, 500, 1, 20, "f4", "none"
    yield "square", 200, 200, 0, 5, "f4", "none"  # not along one axis
    yield "square", 200, 200, 0, 3, "f4", "none"  # a control


def title(cell):
    call, lines, length, axis, window, kind, special = cell
    if call in PROGRAMS:
        return call
    name = f"{call}{window}-{lines}x{length}-axis{axis}-{kind}"
    return name if special == "none" else f"{name}-{special}"


def seconds(cell):
    """About how long a cell takes with all seeds, from the screens. It only sets the parts."""
    call, lines, length, _, window, _, _ = cell
    if call in PROGRAMS:
        return 30.0
    side = window * window if call == "square" else window
    return 1.5 + 100 * max(1e-3, 8e-9 * side * lines * length)


def blocks(some):
    """The cells in order, cut into blocks of about 30 seconds."""
    found, used = [[]], 0.0
    for cell in some:
        if found[-1] and used + seconds(cell) > 33:
            found.append([])
            used = 0.0
        found[-1].append(cell)
        used += seconds(cell)
    return found


def plan(part=None):
    """Second arms with their cells: those of one part, or all."""
    every = list(cells())
    whole = [("pass", every), ("pass-alt", every)]
    if part is None:
        return whole
    return [[(arm, block)] for arm, some in whole for block in blocks(some)][part]


PARTS = sum(len(blocks(some)) for _, some in plan())
