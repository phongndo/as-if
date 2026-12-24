"""The calls of ../audit-losses-plan.md for the loop of worker.py: ufunc.accumulate over strided or
reversed columns, into an array of the caller."""

import random
import sys
from functools import partial
from pathlib import Path

import numpy as np
import worker

PAGE = 4096


def placed(shape, kind, place):
    """An array that starts `place` bytes behind the start of a page, in every process."""
    size = int(np.prod(shape)) * np.dtype(kind).itemsize
    raw = np.empty(size + PAGE, "u1")
    start = (place - raw.ctypes.data) % PAGE
    return raw[start : start + size].view(kind).reshape(shape)


def places(name, seed):
    """Where input and output start. malloc aligns to 16 bytes, so an array can start at any multiple."""
    r = random.Random(f"{name} {seed}")
    return [16 * r.randrange(PAGE // 16) for _ in range(2)]


def call(name, seed):
    """A name is function-type-ROWSxCOLUMNS-way, see CALLS in ../audit_losses.py."""
    function, kind, shape, way = name.split("-")
    rows, columns = map(int, shape.split("x"))
    turned, step = way[:-1] == "back", int(way[-1])
    inside, outside = places(name, seed)
    a = placed((rows, columns * step), kind, inside)
    r = np.random.default_rng(seed)
    if np.dtype(kind).kind == "f":
        a[:] = 1 + 0.01 * r.standard_normal(a.shape)
    else:
        a[:] = r.integers(0, 100, a.shape)
    view = a[:, ::step]
    if turned:
        view = view[:, ::-1]
    out = placed((rows, columns), kind, outside)
    accumulate = getattr(np, function).accumulate
    return lambda: accumulate(view, axis=0, dtype=kind, out=out)


if __name__ == "__main__":
    # Last, so that no file of benchmarks/ hides a module of Python or NumPy
    sys.path.append(str(Path(__file__).parents[1]))
    from audit_losses import CALLS

    worker.CALLS.update({name: partial(call, name) for name in CALLS})
    worker.main()
