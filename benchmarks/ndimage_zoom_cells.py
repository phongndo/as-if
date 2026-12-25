"""The comparisons of ndimage-zoom-plan.md and their parts. Needs no SciPy, so the reader can use it."""

import math

MOST = 256  # inputs in turn

SEEDS = (11, 29, 47)
# (baseline, candidate). stock is the wheel of 1.18.1, main the source of SciPy main built
# here, and pass and pass-alt are that source with the patch, at two places in memory.
PAIRS = (
    ("main", "pass"),
    ("main", "pass-alt"),
    ("stock", "pass"),
    ("stock", "pass-alt"),
    ("stock", "main"),
)
# Main bounds points far outside of the image in the mode nearest before it computes weights,
# and 1.18.1 does not. The last bits differ, so the wheel is no baseline for these calls.
MAIN_ONLY = "rotate30-nearest-1", "far-nearest-3-raw"
# The number at the end of a name is the order of the spline. raw is without the prefilter.
WHOLE = (
    *("zoom2-3-raw", "zoom2-1", "rotate30-1", "rotate30-3"),
    *("zoom2-0", "zoom2-3", "half-1", "half-3-raw", "tenth-1"),
    *("shift2.5-1", "shift2.5-3", "rotate30-2-raw", "map-0", "map-1", "map-3-raw"),
    *("zoom2-grid-constant-1", "rotate30-nearest-1"),
    # 15 of 16 points lie outside of the image
    *("far-constant-1", "far-reflect-1", "far-grid-constant-1", "far-nearest-3-raw"),
)
SMALL = (
    *("zoom2-0", "zoom2-1", "zoom2-3-raw", "half-1", "shift.5-0", "shift.5-1"),
    *("rotate30-same-0", "rotate30-same-1"),
)
# These never reach the functions that the patch changes, which the driver proves. The last is the
# first step of every call with order 2 to 5 that is not raw.
CONTROLS = (
    ("gaussian1", (512, 512), "f8"),
    ("uniform5", (64, 64), "f8"),
    ("spline3", (512, 512), "f8"),
)


def other_versions(packages, requirements):
    """The timed packages that do not have the version in requirements.txt."""
    want = dict(line.split("==") for line in requirements.split())
    names = "numpy", "scipy", "scikit-image"
    return [name for name in names if packages.get(name) != want[name]]


def cells():
    """(call, shape, kind of data)."""
    for shape, kind, calls in (
        ((512, 512), "f8", WHOLE),
        ((512, 512), "f4", ("zoom2-1", "rotate30-1")),
        ((512, 512), "u1", ("zoom2-1", "rotate30-0", "rotate30-same-1")),
        ((1080, 1920), "u1", ("zoom2-1", "half-1", "rotate30-1")),
        ((256, 256, 3), "u1", ("image2-1", "rotate30-1")),
        ((48, 48, 48), "f4", ("zoom2-1", "affine-1")),
        ((32, 32, 32), "f4", ("zoom2-3-raw", "affine-3-raw")),
        ((64, 64, 64), "f4", ("skimage-resize-3",)),
        ((8, 8, 8), "f8", ("zoom2-1",)),
        ((32, 32), "f8", (*SMALL, "zoom2-3", "rotate30-1", "rotate30-3")),
        ((8, 8), "f8", SMALL),
        ((4, 4), "f8", SMALL),
        # Few points of an image
        ((512, 512), "f8", ("points1-1", "points8-0", "points8-1", "points10-1")),
        ((512, 512), "f8", ("points100-0", "points100-1", "points1000-1")),
        ((100000,), "f8", ("points100-1", "zoom2-1")),
        # One or two lines, and very short ones
        ((10,), "f8", ("zoom2-1",)),
        ((1000,), "f8", ("zoom2-1",)),
        ((2, 50000), "f8", ("wide2-1",)),
        ((50000, 2), "f8", ("tall2-1",)),
    ):
        for call in calls:
            yield call, shape, kind
    yield from CONTROLS


def pairs_of(cell):
    return tuple(p for p in PAIRS if cell[0] not in MAIN_ONLY or "stock" not in p)


def turns(cell):
    """How many inputs a comparison takes in turn. Together they are twice the last cache of one
    half of the processor, so that no call finds its input there from the call before. 256 small
    ones are enough that no processor learns the branches of each."""
    _, shape, kind = cell
    size = math.prod(shape) * int(kind[1])  # f8, f4 or u1
    return 1 if size >= 8 << 20 else min(MOST, math.ceil((64 << 20) / size))


def title(cell):
    call, shape, kind = cell
    return f"{call}-{'x'.join(map(str, shape))}-{kind}"


# Milliseconds of a call in main, from the kill test, for calls that need one or more. They only
# set the parts.
MS = {
    "zoom2-3-raw-512x512-f8": 28,
    "zoom2-1-512x512-f8": 9,
    "rotate30-1-512x512-f8": 7,
    "rotate30-3-512x512-f8": 16,
    "zoom2-0-512x512-f8": 3,
    "zoom2-3-512x512-f8": 31,
    "half-3-raw-512x512-f8": 2,
    "shift2.5-1-512x512-f8": 2,
    "shift2.5-3-512x512-f8": 10,
    "rotate30-2-raw-512x512-f8": 10,
    "map-0-512x512-f8": 3,
    "map-1-512x512-f8": 5,
    "map-3-raw-512x512-f8": 11,
    "zoom2-grid-constant-1-512x512-f8": 12,
    "rotate30-nearest-1-512x512-f8": 12,
    "far-constant-1-512x512-f8": 4,
    "far-reflect-1-512x512-f8": 11,
    "far-grid-constant-1-512x512-f8": 8,
    "far-nearest-3-raw-512x512-f8": 21,
    "zoom2-1-512x512-f4": 9,
    "rotate30-1-512x512-f4": 7,
    "zoom2-1-512x512-u1": 9,
    "rotate30-0-512x512-u1": 5,
    "rotate30-same-1-512x512-u1": 5,
    "zoom2-1-1080x1920-u1": 70,
    "half-1-1080x1920-u1": 5,
    "rotate30-1-1080x1920-u1": 50,
    "image2-1-256x256x3-u1": 16,
    "rotate30-1-256x256x3-u1": 5,
    "zoom2-1-48x48x48-f4": 15,
    "affine-1-48x48x48-f4": 3,
    "zoom2-3-raw-32x32x32-f4": 37,
    "affine-3-raw-32x32x32-f4": 3,
    "skimage-resize-3-64x64x64-f4": 112,
    "zoom2-1-100000-f8": 4,
    "wide2-1-2x50000-f8": 4,
    "tall2-1-50000x2-f8": 4,
    "gaussian1-512x512-f8": 3,
    "spline3-512x512-f8": 4,
}
LONGEST = 32  # seconds, by this estimate


def seconds(cell):
    """About how long a cell takes: 90 blocks for each of the 5 pairs, with both arms."""
    return 1.5 + 0.8 * MS.get(title(cell), 0)


def plan(part=None):
    """The cells of one part with their pairs, or of all. The pairs of a long cell may be in two or more parts."""
    if part is None:
        return [(cell, pairs_of(cell)) for cell in cells()]
    found, used = [[]], 0.0
    for cell in cells():
        one, pairs = seconds(cell) / len(PAIRS), pairs_of(cell)
        # As many pairs at a time as fit into a part, and all of them if they do
        size = min(len(pairs), int(LONGEST / one))
        for i in range(0, len(pairs), size):
            some = pairs[i : i + size]
            if found[-1] and used + one * len(some) > LONGEST:
                found.append([])
                used = 0.0
            found[-1].append((cell, some))
            used += one * len(some)
    return found[part] if part >= 0 else found


PARTS = len(plan(-1))
