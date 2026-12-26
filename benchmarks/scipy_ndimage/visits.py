"""Predict every native line buffer before invoking the Python wrapper."""

import ctypes as ct
from collections.abc import Iterable
from typing import NamedTuple

from scipy_ndimage.scenes import Scene

LANES = 16
BUFFER_BYTES = 256000
LIMIT = 512


class Visit(NamedTuple):
    axis: int
    length: int
    size: int
    total: int
    capacity: int
    position: int
    lines: int
    grouped: int
    completed: int
    inplace: int


class Counts(NamedTuple):
    visits: int
    calls: int
    groups: int
    tails: int
    invalid: int

    def repeated(self, reps: int) -> "Counts":
        return Counts(*(n * reps for n in self))

    def check(self, observed, reps: int) -> None:
        if (
            type(reps) is not int
            or reps <= 0
            or not isinstance(observed, (tuple, list))
            or any(type(x) is not int for x in observed)
            or tuple(observed) != self.repeated(reps)
        ):
            raise ValueError(
                f"native visit mismatch for {reps} repetitions: {observed}"
            )


def predict(scene: Scene, *, scalar=False) -> tuple[Visit, ...]:
    """All planned uniform calls take C-order float32 images and reflect edges.

    The second axis of a separable call consumes its own intermediate result.
    A scalar control can force an otherwise eligible input to bypass grouping.
    """
    visits = []
    for _ in range(scene.passes):
        for depth, axis in enumerate(scene.axes):
            length = scene.shape[axis]
            total = scene.units // length
            slots = BUFFER_BYTES // (8 * (length + scene.size - 1))
            grouped = (
                not scalar
                and slots > 0
                and length >= scene.size
                and scene.size in (3, 5, 7)
                and len(scene.shape) in (2, 3)
            )
            width = LANES * ((slots + LANES - 1) // LANES) if grouped else max(1, slots)
            capacity = min(total, width)
            for position in range(0, total, capacity):
                lines = min(total - position, capacity)
                completed = lines // LANES * LANES if grouped else 0
                visits.append(
                    Visit(
                        axis,
                        length,
                        scene.size,
                        total,
                        capacity,
                        position,
                        lines,
                        int(grouped),
                        completed,
                        int(depth > 0),
                    )
                )
    if len(visits) > LIMIT:
        raise ValueError("visit plan too long")
    return tuple(visits)


def counts(visits: Iterable[Visit]) -> Counts:
    """The helper is still called at the last incomplete group."""
    n = calls = groups = tails = 0
    for row in visits:
        n += 1
        calls += row.grouped
        groups += row.completed // LANES
        tails += row.lines - row.completed
    return Counts(n, calls, groups, tails, 0)


class Trace:
    """Supply a one-call plan before a batch and read its counters afterwards."""

    def __init__(self, lib: ct.CDLL, visits: tuple[Visit, ...]):
        self.expected = counts(visits)
        cells = [item for row in visits for item in row]
        if (
            len(visits) > LIMIT
            or len(cells) != 10 * len(visits)
            or any(type(x) is not int or not 0 <= x < 2**32 for x in cells)
        ):
            raise ValueError("native trace layout or range")
        self.plan = (ct.c_uint32 * len(cells))(*cells)
        self.start = lib.asif_start
        self.start.restype = ct.c_int
        self.start.argtypes = (ct.POINTER(ct.c_uint32), ct.c_uint)
        self.stop = lib.asif_stop
        self.stop.restype = None
        self.stop.argtypes = (ct.POINTER(ct.c_uint64),)

    def reset(self):
        if self.start(self.plan, self.expected.visits) != 1:
            raise ValueError("native visit plan rejected")

    def finish(self, reps: int) -> Counts:
        result = (ct.c_uint64 * len(Counts._fields))()
        self.stop(result)
        actual = Counts(*result)
        self.expected.check(actual, reps)
        return actual
