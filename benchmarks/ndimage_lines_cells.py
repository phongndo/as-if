"""The comparisons of ndimage-lines-plan.md and their parts. Needs no SciPy, so the reader can use it."""

from math import prod

SEEDS = (11, 29, 47)
# (baseline, candidate). stock is the wheel, again its source built here, and pass and
# pass-alt are that source with the patch, at two places in memory.
PAIRS = (
    ("again", "pass"),
    ("again", "pass-alt"),
    ("stock", "pass"),
    ("stock", "pass-alt"),
    ("stock", "again"),
)
WHOLE = ("gaussian1", "gaussian2", "uniform5", "spline3")
FEW = ("gaussian1", "uniform5", "spline3")
ONE_AXIS = ("correlate3-0", "correlate3-1", "box3-0", "box3-1")
# The least work for each element, along the first and the second axis
LEAST = ("box3-0", "sobel3-0", "spline3-0"), ("box3-1", "sobel3-1", "spline3-1")
# Next to the limits of the patch: 16 lines, and lines of 256,000 bytes with their ends
EDGES = (
    *((3,), (100,), (100000,)),
    *((5, 5), (7, 9), (16, 2), (16, 16), (40, 3), (64, 64)),
    *((15, 200), (16, 200), (17, 200), (31, 200)),
    *((1, 100000), (100000, 1), (100000, 8), (8, 100000)),
    *((64, 31000), (64, 33000)),
)
# These never reach the functions that the patch changes, which the driver proves.
CONTROLS = (
    ("minimum3-0", (1, 100000), "f4"),
    ("minimum3-1", (64, 64), "f4"),
    ("maximum3", (2000, 2000), "f4"),
    ("median3", (64, 64), "f4"),
)


def cells():
    """(call, shape, kind of data)."""
    for shape, kind, calls in (
        ((2000, 2000), "f4", WHOLE),
        ((1080, 1920), "f4", WHOLE),
        ((1080, 1920), "u1", WHOLE),
        ((2000, 2000), "f8", FEW),
        ((150, 150, 150), "f4", FEW),
        # Columns whose elements share a few cache sets, a bad case for the old code
        ((2048, 2048), "f4", WHOLE),
        ((160, 160, 160), "f4", FEW[:1]),
        # Lines that are not next to each other in memory
        ((600, 600), "every-second-f4", FEW),
        ((600, 600), "fortran-f4", FEW),
        ((600, 600), "c8", FEW),
        # A group of 16 lines that are scattered or cross rows. Version 4 lost here.
        ((300, 300, 3), "f4", LEAST[1]),
        ((300, 300, 3), "u1", LEAST[1]),
        ((600, 600), "channel-f4", LEAST[0]),
        ((600, 600), "channel-u1", LEAST[0]),
        ((600, 600), "c8", LEAST[0]),
        ((600, 600), "field-f4", LEAST[0]),
        ((60, 60, 60), "u1", LEAST[1]),
        ((100, 100, 130), "u1", LEAST[1]),
        ((64, 64), "u1", LEAST[0]),
        *((shape, "f4", FEW) for shape in EDGES),
        *((shape, "f4", ONE_AXIS) for shape in ((16, 16), (64, 64), (1, 100000))),
    ):
        for call in calls:
            yield call, shape, kind
    yield "gaussian1-color", (1000, 1000, 3), "u1"
    for call in ("canny1", "canny2", "ssim", "skimage-gaussian1"):
        yield call, (512, 512), "camera"
    for call in ("zoom-half", "zoom-double", "rotate30"):
        yield call, (1080, 1920), "f4"
    yield from CONTROLS


def title(cell):
    call, shape, kind = cell
    return f"{call}-{'x'.join(map(str, shape))}-{kind}"


# Seconds for a million elements with all pairs and seeds, from the screens. They only set the parts.
COST = {
    "gaussian1": 7,
    "gaussian2": 9,
    "uniform5": 7,
    "maximum3": 13,
    "canny1": 40,
    "canny2": 40,
    "ssim": 52,
    "zoom-half": 16,
    "zoom-double": 31,
    "rotate30": 54,
}
SLOW = (2048, 2048), (160, 160, 160)  # the bad case of the old code
LONGEST = 32  # seconds, by this estimate


def seconds(cell):
    """About how long a cell takes with all pairs and seeds."""
    call, shape, _ = cell
    return (
        1.0 + (1.5 if shape in SLOW else 1.0) * COST.get(call, 12) * prod(shape) / 1e6
    )


def plan(part=None):
    """The cells of one part with their pairs, or of all. The pairs of a long cell may be in two or more parts."""
    if part is None:
        return [(cell, PAIRS) for cell in cells()]
    found, used = [[]], 0.0
    for cell in cells():
        one = seconds(cell) / len(PAIRS)
        # As many pairs at a time as fit into a part, and all of them if they do
        size = min(len(PAIRS), int(LONGEST / one))
        for i in range(0, len(PAIRS), size):
            some = PAIRS[i : i + size]
            if found[-1] and used + one * len(some) > LONGEST:
                found.append([])
                used = 0.0
            found[-1].append((cell, some))
            used += one * len(some)
    return found[part] if part >= 0 else found


PARTS = len(plan(-1))
