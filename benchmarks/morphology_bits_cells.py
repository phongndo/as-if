"""The comparisons of morphology-bits-plan.md and their parts. Needs no SciPy, so the reader can use it."""

from math import prod

SEEDS = (11, 29, 47)
# The address of the first input and of a given output modulo 4096. Each further input of a
# comparison lies 1040 bytes further on. So 256 of them begin at each multiple of 16 once, where
# a block of the allocator can start. All arms take the same arrays.
PLACES = {11: 16, 29: 1392, 47: 2768}
# (baseline, candidate). stock is the wheel, again the C code of SciPy's main branch with
# documented.patch, and pass and pass-alt are that with bits.patch, at two places in memory.
PAIRS = (
    ("again", "pass"),
    ("again", "pass-alt"),
    ("stock", "pass"),
    ("stock", "pass-alt"),
    ("stock", "again"),
)
# Other libraries. These comparisons decide nothing.
OTHERS = ("opencv", "skimage", "fillvoids")

BOTH = "erosion", "dilation"
GIVEN = "erosion-cross", "dilation-cross", "erosion-full", "dilation-full"
SMALL = (*BOTH, *GIVEN)
# These run only functions of the module that the patch leaves alone, which the driver proves.
CONTROLS = (
    ("chamfer", (64, 64), "noise"),
    ("chamfer", (512, 512), "blobs"),
)


def cells():
    """(call, shape, kind of data)."""
    for shape, kind, calls in (
        # Small images, where only the fixed cost of a call counts
        ((1, 1), "noise", (*SMALL, "fill-holes", "erosion-cross-into")),
        ((3, 3), "noise", (*SMALL, "same-erosion", "same-dilation", "fill-holes")),
        ((8, 8), "noise", (*SMALL, "same-erosion", "same-dilation", "fill-holes")),
        ((8, 8), "noise", ("dilation-last-axis",)),
        ((8, 8), "blobs", GIVEN),
        ((8, 8), "false", (*GIVEN, "fill-holes")),
        ((8, 8), "true", ("dilation-cross", "dilation-full")),
        ((16, 16), "noise", (*SMALL, "same-erosion", "same-dilation", "fill-holes")),
        ((16, 16), "blobs", (*GIVEN, "fill-holes")),
        ((16, 16), "true", GIVEN),
        ((24, 24), "noise", GIVEN),
        ((32, 32), "noise", GIVEN),
        ((64, 64), "noise", (*BOTH, "erosion-full", "dilation-full", "fill-holes")),
        ((64, 64), "noise", ("dilation-full-one",)),  # the same image again and again
        ((64, 64), "blobs", (*BOTH, "erosion-full", "dilation-full", "fill-holes")),
        ((64, 64), "true", (*BOTH, "fill-holes")),
        ((64, 64), "false", (*BOTH, "fill-holes")),
        ((24, 24), "noise", ("same-erosion", "same-dilation")),
        # Ordinary images and volumes
        ((512, 512), "noise", (*SMALL[:2], "erosion-disk5", "dilation-disk5")),
        ((512, 512), "noise", ("erosion-5", "opening", "closing-3", "propagation")),
        ((512, 512), "noise", ("fill-holes",)),
        ((512, 512), "blobs", (*SMALL[:2], "erosion-disk5", "dilation-disk5")),
        ((512, 512), "blobs", ("erosion-full", "dilation-full")),
        ((512, 512), "blobs", ("erosion-5", "dilation-5", "opening", "closing-3")),
        ((512, 512), "blobs", ("propagation", "fill-holes", "dilation-last-axis")),
        ((2048, 2048), "blobs", ("erosion", "fill-holes")),
        ((128, 128, 128), "blobs", ("erosion", "dilation-3", "fill-holes")),
        # Long and thin
        ((1, 100000), "noise", (*BOTH, "fill-holes")),
        ((100000, 1), "noise", (*BOTH, "fill-holes")),
        ((2, 100000), "noise", (*BOTH, "fill-holes")),
        ((100000, 2), "noise", (*BOTH, "fill-holes")),
        ((100000, 2), "true", ("dilation-full-3", "fill-holes")),
        ((100000, 2), "false", ("erosion-full-3",)),
        # A background that is one long path, along the rows and across them
        ((512, 512), "path", ("fill-holes", "masked-200")),
        ((512, 512), "path-across", ("fill-holes",)),
        ((64, 64), "path-across", ("fill-holes",)),
        # Other types and other orders in memory
        ((16, 16), "blobs-u1", BOTH),
        ((16, 16), "blobs-i8", BOTH),
        ((16, 16), "blobs-f8", BOTH),
        *(((512, 512), f"blobs-{t}", ("erosion",)) for t in ("u1", "i2", "i4", "f4")),
        *(((512, 512), f"blobs-{t}", (*BOTH, "fill-holes")) for t in ("i8", "f8")),
        ((16, 16), "blobs-strided", BOTH),
        ((512, 512), "blobs-strided", BOTH),
        ((512, 512), "blobs-transposed", BOTH),
        ((512, 512), "blobs-mirrored", BOTH),
        ((512, 512), "blobs", ("erosion-masked", "erosion-into-f8", "erosion-in-place")),
        # A program: the distances from the surface of one volume to that of another. Most
        # of its time goes into a function that the patch leaves alone.
        ((64, 64, 64), "blobs", ("surface",)),
        # Many short axes, so lines of few elements, with a structure along the last axis
        ((4, 4, 4, 4, 4), "false", ("erosion-last-axis",)),
        ((2,) * 10, "false", ("erosion-last-axis", "erosion-last-axis-2")),
        # The worst that a search over such shapes found, see the plan
        ((2,) * 12, "false", ("erosion-last-axis-until",)),
        ((3,) * 7, "false", ("erosion-last-axis-until",)),
        ((8, 4, 4, 4, 4), "false", ("erosion-last-axis",)),
        ((9, 9, 9, 9), "false", ("erosion-last-axis",)),
        # Small volumes just above the limit for the old loop
        ((8, 8, 7), "false", ("erosion", "erosion-1x1x3")),
        ((8, 8, 7), "true", ("dilation",)),
        ((9, 9, 9), "false", ("erosion", "erosion-3x1x1")),
        # A structure of 21 x 1 on steep stripes: 3 and 10 iterations, and until nothing changes
        ((512, 512), "stripes", ("erosion-tall-3", "erosion-tall-10", "erosion-tall")),
        # Every array comes from the operating system, page by page
        ((512, 512), "blobs", ("erosion-new-memory",)),
        ((2048, 2048), "blobs", ("erosion-new-memory",)),
    ):  # fmt: skip
        for call in calls:
            yield call, shape, kind
    yield from CONTROLS


# What a user can do today: (library, cell)
ELSEWHERE = (
    ("opencv", ("erosion-cross", (16, 16), "noise")),
    ("opencv", ("erosion", (64, 64), "blobs")),
    ("opencv", ("erosion", (512, 512), "blobs")),
    ("opencv", ("erosion", (2048, 2048), "blobs")),
    ("opencv", ("erosion-disk5", (512, 512), "blobs")),
    ("opencv", ("erosion-5", (512, 512), "blobs")),
    ("skimage", ("erosion", (64, 64), "blobs")),
    ("skimage", ("erosion", (512, 512), "blobs")),
    ("skimage", ("erosion-disk5", (512, 512), "blobs")),
    ("fillvoids", ("fill-holes", (64, 64), "blobs")),
    ("fillvoids", ("fill-holes", (512, 512), "blobs")),
    ("fillvoids", ("fill-holes", (128, 128, 128), "blobs")),
)


def title(cell):
    call, shape, kind = cell
    return f"{call}-{'x'.join(map(str, shape))}-{kind}"


def pairs(cell):
    """The pairs of arms of a cell."""
    return PAIRS + tuple((lib, "pass") for lib, c in ELSEWHERE if c == cell)


WIDTH = {"i2": 2, "i4": 4, "f4": 4, "i8": 8, "f8": 8}  # bytes of an element, else 1
# These calls read two arrays of that size.
TWO = "surface", "propagation", "masked-200", "erosion-masked"


def inputs(cell):
    """How many inputs a comparison takes in turn: as many as make 64 MiB, at most 256.

    That is twice the last cache, so an input comes back only after it has left the cache, and
    the branch predictor cannot learn it. A power of two. One comparison repeats a single input,
    to show the difference.
    """
    call, shape, kind = cell
    if call.endswith("-one"):
        return 1
    size = prod(shape) * WIDTH.get(kind.rpartition("-")[2], 1) * (1 + (call in TWO))
    return min(256, 1 << (((64 << 20) - 1) // size).bit_length())


# Seconds for all pairs and seeds, from the last screen. They only set the parts.
USUAL = 1.8
SECONDS = {
    "closing-3-512x512-blobs": 4,
    "closing-3-512x512-noise": 6,
    "dilation-100000x1-noise": 8,
    "dilation-100000x2-noise": 4,
    "dilation-1x100000-noise": 8,
    "dilation-2x100000-noise": 9,
    "dilation-3-128x128x128-blobs": 10,
    "dilation-5-512x512-blobs": 3,
    "dilation-512x512-blobs": 4,
    "dilation-512x512-blobs-f8": 3,
    "dilation-512x512-blobs-i8": 3,
    "dilation-512x512-blobs-mirrored": 3,
    "dilation-512x512-blobs-strided": 3,
    "dilation-512x512-noise": 10,
    "dilation-disk5-512x512-blobs": 16,
    "dilation-disk5-512x512-noise": 11,
    "dilation-full-512x512-blobs": 5,
    "dilation-last-axis-512x512-blobs": 4,
    "erosion-100000x1-noise": 9,
    "erosion-100000x2-noise": 4,
    "erosion-128x128x128-blobs": 10,
    "erosion-1x100000-noise": 8,
    "erosion-2048x2048-blobs": 10,
    "erosion-2x100000-noise": 9,
    "erosion-5-512x512-blobs": 3,
    "erosion-5-512x512-noise": 7,
    "erosion-512x512-blobs": 6,
    "erosion-512x512-blobs-f4": 4,
    "erosion-512x512-blobs-f8": 3,
    "erosion-512x512-blobs-i2": 4,
    "erosion-512x512-blobs-i4": 4,
    "erosion-512x512-blobs-i8": 3,
    "erosion-512x512-blobs-mirrored": 3,
    "erosion-512x512-blobs-strided": 3,
    "erosion-512x512-blobs-u1": 5,
    "erosion-512x512-noise": 10,
    "erosion-64x64-blobs": 4,
    "erosion-disk5-512x512-blobs": 34,
    "erosion-disk5-512x512-noise": 11,
    "erosion-full-512x512-blobs": 6,
    "erosion-full-64x64-blobs": 2,
    "erosion-in-place-512x512-blobs": 4,
    "erosion-into-f8-512x512-blobs": 4,
    "erosion-masked-512x512-blobs": 7,
    "erosion-new-memory-2048x2048-blobs": 9,
    "erosion-tall-10-512x512-stripes": 9,
    "erosion-tall-3-512x512-stripes": 7,
    "erosion-tall-512x512-stripes": 14,
    "erosion-new-memory-512x512-blobs": 5,
    "fill-holes-100000x1-noise": 14,
    "fill-holes-100000x2-noise": 6,
    "fill-holes-100000x2-true": 2,
    "fill-holes-128x128x128-blobs": 20,
    "fill-holes-1x100000-noise": 13,
    "fill-holes-2048x2048-blobs": 20,
    "fill-holes-2x100000-noise": 11,
    "fill-holes-512x512-blobs": 7,
    "fill-holes-512x512-blobs-f8": 4,
    "fill-holes-512x512-blobs-i8": 6,
    "fill-holes-512x512-noise": 12,
    "fill-holes-512x512-path": 19,
    "fill-holes-512x512-path-across": 5,
    "fill-holes-64x64-blobs": 3,
    "fill-holes-64x64-false": 4,
    "fill-holes-64x64-noise": 3,
    "fill-holes-64x64-path-across": 3,
    "masked-200-512x512-path": 5,
    "opening-512x512-blobs": 5,
    "opening-512x512-noise": 9,
    "propagation-512x512-blobs": 7,
    "propagation-512x512-noise": 11,
    "same-dilation-16x16-noise": 7,
    "same-dilation-24x24-noise": 17,
    "same-erosion-16x16-noise": 12,
    "same-erosion-24x24-noise": 34,
    "surface-64x64x64-blobs": 23,
}
LONGEST = 30  # seconds, by this estimate


def seconds(cell):
    return SECONDS.get(title(cell), USUAL)


def plan(part=None):
    """The cells of one part with their pairs, or of all. The pairs of a long cell may be in two or more parts."""
    if part is None:
        return [(cell, pairs(cell)) for cell in cells()]
    found, used = [[]], 0.0
    for cell in cells():
        every = pairs(cell)
        one = seconds(cell) / len(every)
        # As many pairs at a time as fit into a part, and all of them if they do
        size = min(len(every), max(1, int(LONGEST / one)))
        for i in range(0, len(every), size):
            some = every[i : i + size]
            if found[-1] and used + one * len(some) > LONGEST:
                found.append([])
                used = 0.0
            found[-1].append((cell, some))
            used += one * len(some)
    return found[part] if part >= 0 else found


PARTS = len(plan(-1))
