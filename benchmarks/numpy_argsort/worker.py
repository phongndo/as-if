"""Run calls that reach NumPy's stable argsort or its sort of bytes, with a NumPy of their own.

argsort.py starts one worker per arm and writes "NAME HOW SEED REPEATS" lines. HOW is "stable",
"default" for NumPy's default argsort, which is not stable, "existing" for the radix sort of
bytes that NumPy has, or "polars". A worker answers with
the nanoseconds of all repeats, those of them that it waited for the CPU, the number of
elements and the digest of the last result.
"""

import hashlib
import os
import sys
import time

import numpy as np

MILLION = 1_000_000


def distinct(r, n, kind):
    """Random numbers without two equal ones, so that every correct argsort gives one answer."""
    if kind == "f8":
        x = r.random(n)
    elif kind == "M8":  # nanoseconds of one year
        x = r.integers(0, 365 * 86400 * 10**9, n) + 17 * 10**17
    else:
        x = np.frombuffer(r.bytes(n * int(kind[1])), kind).copy()
    if kind in ("f8", "i8", "M8") and len(np.unique(x)) != n:
        raise ValueError("two equal keys")
    return x.view("M8[ns]") if kind == "M8" else x


def far(r, n):  # small numbers and one that is far away
    x = r.integers(0, 10**6, n)
    x[n // 2] = 2**62
    return x


def with_nan(r, n):
    return np.where(r.random(n) < 0.01, np.nan, r.random(n))


def swapped(r, n):
    x = np.sort(r.random(n))
    i, j = r.integers(0, n, (2, 10))
    x[i], x[j] = x[j], x[i]
    return x


def cut(r, n, lengths, order=None):
    """Sorted parts one after the other: random ones, or one sorted array in another order."""
    ends = np.cumsum(lengths)[:-1]
    if order is None:
        return np.concatenate([np.sort(p) for p in np.split(r.random(n), ends)])
    parts = np.split(np.sort(r.random(n)), ends)
    return np.concatenate([parts[i] for i in order(len(parts))])


FILLS = {
    **{k: lambda r, n, k=k: distinct(r, n, k) for k in ("f8", "f4", "i8", "i4", "M8")},
    "few": lambda r, n: r.integers(0, 100, n),
    "far": far,
    "nan": with_nan,
    "sorted": lambda r, n: np.sort(r.random(n)),
    "reversed": lambda r, n: np.sort(r.random(n))[::-1].copy(),
    "equal": lambda r, n: np.full(n, 3.0),
    "ties": lambda r, n: np.sort(r.integers(0, 100, n))[::-1].copy(),
    "jitter": lambda r, n: np.arange(n) + 2 * r.random(n),  # neighbours change places
    "swapped": swapped,
    "tail": lambda r, n: cut(r, n, [n - n // 100] + [1] * (n // 100)),
    "halves": lambda r, n: cut(r, n, [n // 2] * 2),
    "uneven": lambda r, n: cut(r, n, [n - n // 10, n // 10]),
    "shuffled": lambda r, n: cut(
        r, n, [n // 16] * 15 + [n - n // 16 * 15], r.permutation
    ),
    "parts": lambda r, n: cut(r, n, [n // 32] * 31 + [n - n // 32 * 31], r.permutation),
    "organ": lambda r, n: np.minimum(np.arange(n), np.arange(n)[::-1]) * 1.0,
}


def argsort(fill, rows, n, each=False):
    """One array, the rows of a matrix, or arrays of their own, each with a call of its own."""

    def make(r, how):
        a = np.stack([FILLS[fill](r, n) for _ in range(rows)])
        kind = "stable" if how == "stable" else None
        if each:
            arrays = [x.copy() for x in a]
            return lambda: np.stack([np.argsort(x, kind=kind) for x in arrays])
        a = a[0] if rows == 1 else a
        return lambda: np.argsort(a, kind=kind)

    return make


def descending(r, how):
    a = r.random(MILLION)
    return lambda: np.argsort(a, stable=True, descending=True)


def lexsort(n, *keys):
    def make(r, how):
        make_key = {
            "f8": lambda: r.random(n),
            "group": lambda: r.integers(0, 1000, n),
            "i4": lambda: r.integers(0, 20_000, n, np.int32),
        }
        arrays = [make_key[k]() for k in keys]
        return lambda: np.lexsort(arrays)

    return make


def unique(n, **which):
    def make(r, how):
        a = r.integers(0, 10**9, n)
        return lambda: np.concatenate(np.unique(a, **which))

    return make


def intersect(r, how):
    a, b = (np.unique(r.integers(0, 10**7, MILLION)) for _ in range(2))
    return lambda: np.concatenate(np.intersect1d(a, b, True, return_indices=True))


SMALL = 200_000  # elements over all rows
CALLS = {
    **{
        f"argsort-{k}-{n}": argsort(k, 1, n)
        for k in FILLS
        for n in (100_000, MILLION, 4 * MILLION)
    },
    **{
        f"rows-{k}-{n}": argsort(k, SMALL // n, n)
        for k in FILLS
        for n in (10, 50, 200, 300, 511, 512, 1000, 2000, 5000, 10_000)
    },
    **{
        f"arrays-{k}-{n}": argsort(k, SMALL // n, n, each=True)
        for k in FILLS
        for n in (10, 200, 300, 512, 1000)
    },
    "descending-f8-1000000": descending,
    "lexsort-2-100000": lexsort(100_000, "f8", "group"),
    "lexsort-2-1000000": lexsort(MILLION, "f8", "group"),
    "lexsort-3-1000000": lexsort(MILLION, "i4", "i4", "i4"),
    "unique-index-1000000": unique(MILLION, return_index=True),
    "unique-inverse-100000": unique(100_000, return_inverse=True),
    "intersect1d-1000000": intersect,
}


def photo(r, height=1080, width=1920):
    """Smooth shapes and noise in 8 bits, as a grey image has them."""
    y, x = np.ogrid[0:height, 0:width]
    waves = np.sin(x / 90 + r.random()) * np.cos(y / 70) * 60 + x / 20
    return np.clip(waves + r.normal(90, 6, (height, width)), 0, 255).astype(np.uint8)


BYTE_FILLS = {
    "random": lambda r, n: r.integers(0, 256, n, np.uint8),
    "sorted": lambda r, n: np.sort(r.integers(0, 256, n, np.uint8)),
    "reversed": lambda r, n: np.sort(r.integers(0, 256, n, np.uint8))[::-1].copy(),
    "signed": lambda r, n: r.integers(-128, 128, n, np.int8),
    "bool": lambda r, n: r.random(n) < 0.3,
    "few": lambda r, n: r.integers(0, 10, n, np.uint8),
    "equal": lambda r, n: np.full(n, 7, np.uint8),
}


def sort_bytes(fill, n):
    """Rows of n bytes, each sorted in one call of the loop."""

    def make(r, how):
        rows = max(1, SMALL // n)
        a = np.stack([BYTE_FILLS[fill](r, n) for _ in range(rows)])
        kind = "stable" if how == "existing" else None
        return lambda: np.sort(a, axis=-1, kind=kind)

    return make


def of_photo(function):
    def make(r, how):
        a = photo(r)
        kind = "stable" if how == "existing" else None
        return lambda: function(a, kind)

    return make


BYTES = {
    **{
        f"bytes-{k}-{n}": sort_bytes(k, n)
        for k in BYTE_FILLS
        for n in (10, 50, 96, 192, 1000, 100_000, 10_000_000)
    },
    "image-sort-rows": of_photo(lambda a, kind: np.sort(a, kind=kind)),
    "image-sort-columns": of_photo(lambda a, kind: np.sort(a, axis=0, kind=kind)),
    "image-unique-counts": of_photo(
        lambda a, kind: np.concatenate(np.unique(a, return_counts=True))
    ),
}


def table(r, n):
    seconds = np.sort(r.integers(0, 365 * 86400, n)) + 17 * 10**8
    return {
        "group": r.integers(0, 1000, n),
        "x": r.random(n),
        "y": r.random(n),
        "id": r.integers(0, 10**9, n),
        "sensor": r.integers(0, 500, n).astype(np.int32),
        "time": (seconds[r.permutation(n)] * 10**6).view("M8[us]"),
        "row": np.arange(n),
    }


def order_by(n, *keys, ready=False):
    """DataFrame.sort_values, or the stable sort of Polars on one thread."""

    def make(r, how):
        data = table(r, n)
        if ready:
            order = np.lexsort([data[k] for k in reversed(keys)])
            data = {k: v[order] for k, v in data.items()}
        by = list(keys)
        if how == "polars":
            import polars

            frame = polars.DataFrame(data)
            return lambda: frame.sort(by, maintain_order=True)
        import pandas

        frame = pandas.DataFrame(data)
        if len(by) == 1:
            return lambda: frame.sort_values(by[0], kind="stable")
        return lambda: frame.sort_values(by)

    return make


def sort_index(r, how):
    import pandas

    frame = pandas.DataFrame(table(r, MILLION)).set_index(["group", "id"])
    return lambda: frame.sort_index()


def labels(r, n):
    y = r.integers(0, 2, n)
    return y, r.standard_normal(n) + y


def roc(n):
    def make(r, how):
        from sklearn.metrics import roc_auc_score

        y, score = labels(r, n)
        return lambda: roc_auc_score(y, score)

    return make


def precision(r, how):
    from sklearn.metrics import average_precision_score

    y, score = labels(r, MILLION)
    return lambda: average_precision_score(y, score)


def duplicates(r, how):
    from scipy.sparse import coo_array

    side = 20_000
    at = r.integers(0, side, (2, MILLION), np.int32)
    data = r.random(MILLION)

    def call():
        a = coo_array((data, (at[0], at[1])), shape=(side, side))
        a.sum_duplicates()
        return a

    return call


def kendall(r, how):
    from scipy.stats import kendalltau

    x = r.standard_normal(100_000)
    y = x + r.standard_normal(100_000)
    return lambda: tuple(kendalltau(x, y))


PROGRAMS = {
    "frame-group-x-1000": order_by(1000, "group", "x"),
    "frame-group-x-100000": order_by(100_000, "group", "x"),
    "frame-group-x-1000000": order_by(MILLION, "group", "x"),
    "frame-x-y-1000000": order_by(MILLION, "x", "y"),
    "frame-sensor-time-1000000": order_by(MILLION, "sensor", "time"),
    "frame-x-1000000": order_by(MILLION, "x"),
    "frame-ready-1000000": order_by(MILLION, "group", "x", ready=True),
    "frame-index-1000000": sort_index,
    "roc-auc-100000": roc(100_000),
    "roc-auc-1000000": roc(MILLION),
    "average-precision-1000000": precision,
    "sum-duplicates-1000000": duplicates,
    "kendalltau-100000": kendall,
}


def words(x):
    """The bytes of a result: every column of a frame, the three arrays of a sparse one."""
    if isinstance(x, np.ndarray):
        return f"{x.dtype.str} {x.shape} ".encode() + x.tobytes()
    if hasattr(x, "columns"):
        return b"".join(words(np.ascontiguousarray(x[c].to_numpy())) for c in x.columns)
    if hasattr(x, "sum_duplicates"):
        return b"".join(words(np.asarray(v)) for v in (x.row, x.col, x.data))
    return repr(x).encode()


def waited(counters):
    """The time that this thread waited for the CPU. Reading the file as text would take memory
    from the heap by the length of its numbers, and later results could lie elsewhere in one arm."""
    return int(os.pread(counters, 128, 0).split()[1])


def main():
    # A batch job does not interrupt the script that wakes it, which then waits for the pipe
    # and not for the CPU.
    os.sched_setscheduler(0, os.SCHED_BATCH, os.sched_param(0))
    made = None
    counters = os.open("/proc/thread-self/schedstat", os.O_RDONLY)
    print(np._core._multiarray_umath.__file__, flush=True)
    for line in sys.stdin:
        name, how, seed, repeats = line.split()
        if made != (name, how, seed):
            call = x = None  # frees the arrays of the call before
            call = {**CALLS, **BYTES, **PROGRAMS}[name.removeprefix("new-")](
                np.random.default_rng(int(seed)), how
            )
            made = name, how, seed
        again = range(int(repeats))
        wait, busy = waited(counters), time.process_time_ns()
        begin = time.monotonic_ns()
        for _ in again:
            x = None  # else two results take turns in memory, and only one of them is new
            x = call()
        elapsed = time.monotonic_ns() - begin
        wait, busy = waited(counters) - wait, time.process_time_ns() - busy
        if how == "polars":  # works in a thread of its own, for which this one waits
            wait = max(elapsed - busy, 0)
        print(elapsed, wait, hashlib.sha256(words(x)).hexdigest(), flush=True)


if __name__ == "__main__":
    main()
