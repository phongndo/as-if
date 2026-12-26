"""Predict one public call and validate a whole batch of native visits."""

import ctypes as ct
from typing import NamedTuple

from record import require

from scipy_ndimage import visits
from scipy_ndimage.scenes import Scene


class Visit(NamedTuple):
    axis: int
    length: int
    total: int
    size: int
    capacity: int
    position: int
    lines: int
    strip: int
    copies: int
    inplace: int


class Counts(NamedTuple):
    visits: int
    fast: int
    pixels: int
    copies: int
    invalid: int

    def check(self, actual, reps):
        require(
            type(reps) is int
            and reps > 0
            and isinstance(actual, (tuple, list))
            and all(type(x) is int for x in actual)
            and tuple(actual) == tuple(x * reps for x in self),
            f"snapshot visit mismatch for {reps} repetitions {actual}",
        )


def width(height, columns):
    """The first dangerous column distance. A zero residue needs a full page."""
    return min(
        columns,
        min((i * columns % 1024 or 1024 for i in range(1, height)), default=columns),
    )


def predict(scene: Scene, *, fallback=False, inplace=False):
    """Inputs use the checked study's C-order binary32 metadata unless forced off."""
    result = []
    for v in visits.predict(scene, scalar=True):
        strip = copies = 0
        if (
            not fallback
            and len(scene.shape) == 2
            and scene.size in (3, 5, 7)
            and scene.size <= v.length <= 32001 - scene.size
        ):
            if v.axis:
                strip = 1024
                copies = (v.length * v.lines + strip - 1) // strip
            else:
                strip = width(v.length, v.total)
                copies = v.length * ((v.lines + strip - 1) // strip)
        result.append(
            Visit(
                v.axis,
                v.length,
                v.total,
                v.size,
                v.capacity,
                v.position,
                v.lines,
                strip,
                copies,
                int(inplace or v.inplace),
            )
        )
    return tuple(result)


def counts(steps):
    return Counts(
        len(steps),
        sum(v.strip > 0 for v in steps),
        sum(v.lines * v.length for v in steps),
        sum(v.copies for v in steps),
        0,
    )


class Trace:
    def __init__(self, lib, steps):
        require(
            len(steps) <= visits.LIMIT
            and all(type(v) is Visit for v in steps)
            and all(type(x) is int and 0 <= x < 2**64 for v in steps for x in v),
            "snapshot trace shape or word range",
        )
        self.expected = counts(steps)
        words = [x for v in steps for x in v]
        self.plan = (ct.c_uint64 * len(words))(*words)
        self.start = lib.asif_plan
        self.start.restype = ct.c_int
        self.start.argtypes = (ct.POINTER(ct.c_uint64), ct.c_uint)
        self.stop = lib.asif_report
        self.stop.restype = None
        self.stop.argtypes = (ct.POINTER(ct.c_uint64),)

    def reset(self):
        require(self.start(self.plan, self.expected.visits) == 1, "cannot arm trace")

    def finish(self, reps):
        record = (ct.c_uint64 * len(Counts._fields))()
        self.stop(record)
        actual = Counts(*record)
        self.expected.check(actual, reps)
        return actual
