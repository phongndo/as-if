"""Run calls that reach ufunc.accumulate, in a process with its own NumPy.

accumulate.py starts one worker per arm and writes "NAME SEED REPEATS" lines. A worker
answers with the nanoseconds of all repeats, those of them that it waited for the CPU,
and the digest of the last result.
"""

import hashlib
import mmap
import os
import sys
import time
from pathlib import Path

import numpy as np

SHAPES = {
    "2x1000": (2, 1000),
    "10x100": (10, 100),
    "100x32": (100, 32),
    "1000x32": (1000, 32),
    "1000x100": (1000, 100),
    "1000x1000": (1000, 1000),
    "365x73x144": (365, 73, 144),
    "1500x2000": (1500, 2000),
    "1024x1024": (1024, 1024),
    "20x100000": (20, 100_000),
}
# Cells the patch leaves to the original loop
KEPT = {
    "1000x3": ((1000, 3), 0, "C"),
    "100000x3": ((100_000, 3), 0, "C"),
    "1000x31": ((1000, 31), 0, "C"),
    "last-1000x1000": ((1000, 1000), 1, "C"),
    "fortran-1000x1000": ((1000, 1000), 0, "F"),
    "one-100000": ((100_000,), 0, "C"),
    "one-10": ((10,), 0, "C"),
    "small-10x12": ((10, 12), 0, "C"),
    "small-3x3": ((3, 3), 0, "C"),
}
UFUNCS = {"cumsum": np.add, "cumprod": np.multiply, "cummax": np.maximum}


def normal(seed, shape, kind="f8", scale=0.01):
    return (np.random.default_rng(seed).standard_normal(shape) * scale).astype(kind)


def accumulate(function, shape, axis=0, order="C", kind="f8"):
    ufunc = UFUNCS[function]

    def make(seed):
        scale = 0.01 if np.dtype(kind).kind == "f" else 1000
        a = np.asarray(normal(seed, shape, kind, scale), order=order)
        if function == "cumprod":
            a += 1
        return lambda: ufunc.accumulate(a, axis=axis)

    return make


def new_memory(seed):
    a = normal(seed, (1500, 2000))

    def call():
        out = np.frombuffer(mmap.mmap(-1, a.nbytes)).reshape(a.shape)
        return np.cumsum(a, axis=0, out=out)

    return call


def integral(shape, kind):
    def make(seed):
        from skimage.transform import integral_image

        r = np.random.default_rng(seed)
        a = r.random(shape) if kind == "f8" else r.integers(0, 256, shape, kind)
        return lambda: integral_image(a)

    return make


def sauvola(seed):
    from skimage.filters import threshold_sauvola

    a = np.random.default_rng(seed).random((720, 1280))
    return lambda: threshold_sauvola(a, 25)


def trapezoid(seed):
    from scipy.integrate import cumulative_trapezoid

    a, t = normal(seed, (365, 73, 144)), np.arange(365.0) ** 1.01
    return lambda: cumulative_trapezoid(a, t, axis=0)


def climate(seed):
    import xarray

    a = xarray.DataArray(normal(seed, (365, 73, 144), "f4"), dims=("time", "y", "x"))
    return lambda: a.cumsum("time").values


def nancumsum(seed):
    a = normal(seed, (365, 73, 144))
    a.flat[np.random.default_rng(seed).integers(a.size, size=a.size // 100)] = np.nan
    return lambda: np.nancumsum(a, axis=0)


def frame(call, shape=(2520, 500)):
    def make(seed):
        import pandas

        a = pandas.DataFrame(normal(seed, shape))
        b = (1 + a).cumprod() if call == "drawdown" else a
        return {
            "cumsum": lambda: b.cumsum().values,
            "returns": lambda: (1 + b).cumprod().values,
            "drawdown": lambda: (b / b.cummax() - 1).values,
        }[call]

    return make


CALLS = {
    **{
        f"{f}-{s}": accumulate(f, SHAPES[s])
        for s in SHAPES
        for f in UFUNCS
        if f == "cumsum" or s in ("1000x32", "1000x1000", "1500x2000")
    },
    "cumsum-new-1500x2000": new_memory,
    "cumsum-f4-1000x1000": accumulate("cumsum", (1000, 1000), kind="f4"),
    **{
        f"cumsum-{k}-{n}x32": accumulate("cumsum", (n, 32), kind=t)
        for k, t in (("f4", "f4"), ("i8", "i8"), ("m8", "m8[ns]"))
        for n in (100, 1000)
    },
    **{f"kept-{k}": accumulate("cumsum", *v) for k, v in KEPT.items()},
}
PROGRAMS = {
    "integral-1080p": integral((1080, 1920), "f8"),
    "integral-1080p-u1": integral((1080, 1920), "u1"),
    "integral-512": integral((512, 512), "f8"),
    "sauvola-720p": sauvola,
    "trapezoid": trapezoid,
    "climate": climate,
    "nancumsum": nancumsum,
    "frame-cumsum": frame("cumsum"),
    "frame-cumsum-narrow": frame("cumsum", (20_000, 10)),
    "frame-returns": frame("returns"),
    "frame-drawdown": frame("drawdown"),
}


def waited():
    return int(Path("/proc/thread-self/schedstat").read_text().split()[1])


def main():
    # A batch job does not interrupt the script that wakes it, which then waits for the pipe
    # and not for the CPU.
    os.sched_setscheduler(0, os.SCHED_BATCH, os.sched_param(0))
    made = None
    print(np._core._multiarray_umath.__file__, flush=True)
    for line in sys.stdin:
        name, seed, repeats = line.split()
        if made != (name, seed):
            call = None  # frees the arrays of the call before
            call = {**CALLS, **PROGRAMS}[name](int(seed))
            made = name, seed
        again = range(int(repeats))
        wait = waited()
        begin = time.monotonic_ns()
        for _ in again:
            x = None  # else two results take turns in memory, and only one of them is new
            x = call()
        elapsed = time.monotonic_ns() - begin
        wait = waited() - wait
        words = np.ascontiguousarray(x)
        head = f"{words.dtype.str} {words.shape} ".encode()
        print(
            elapsed,
            wait,
            x.size,
            hashlib.sha256(head + words.tobytes()).hexdigest(),
            flush=True,
        )


if __name__ == "__main__":
    main()
