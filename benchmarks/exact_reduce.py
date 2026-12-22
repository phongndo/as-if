"""Time ExactReduce on reduction kernels and on whole sqlite-vec queries.

See exact-reduce-v3-plan.md. --check compares every output without timing.
"""

import argparse
import ctypes as ct
import os
import shutil
from pathlib import Path

from trial import Buffer, Session, digest

BUILD = Path("build")
FRESH = BUILD / "fresh"
SEEDS = (11, 29, 47)
KERNEL_LIBS = [BUILD / "bench-reduce.so", BUILD / "bench-reduce-alt.so"]
LEVELS = {"sse2": 0, "avx2": 1, "znver5": 2}
ARMS = {"stock": 0, "exact": 1, "gcc": 2, "hand": 3}
KNN_LEVELS = ("avx2", "znver5")
KNN_BUILDS = ("stock", "exact", "gcc")
KNN_LIBS = [
    BUILD / f"bench-knn-{b}-{t}{alt}.so"
    for alt in ("", "-alt")
    for t in KNN_LEVELS
    for b in KNN_BUILDS
]
BYTES, SMALL = 0, 1
MAIN = ("sum_d", "square_i", "dot_i", "cosine", "count_d", "power", "words", "moments")
WIDTH = {"power": 2, "words": 4}
TRIPS = (8, 16, 24, 25, 31, 32, 33, 47, 48, 64, 128, 768, 4096)


def kernel_cells():
    """(loop, level, iterations, rows, input kind, start, baseline)."""

    def rows(loop, trips):
        return max(1, 24576 // (trips * WIDTH.get(loop, 1)))

    def kind(loop):
        return SMALL if loop in ("square_i", "dot_i", "cosine") else BYTES

    for level in ("znver5", "sse2"):
        for loop in MAIN:
            for n in TRIPS:
                yield loop, level, n, rows(loop, n), kind(loop), 0.0, "stock"
            yield loop, level, 768, rows(loop, 768), kind(loop), 0.0, "gcc"
    for loop in MAIN:
        for n in (24, 768):
            yield loop, "avx2", n, rows(loop, n), kind(loop), 0.0, "stock"
    for loop in ("square_i", "dot_i"):
        yield loop, "znver5", 768, 32, SMALL, 0.0, "hand"
    # Refused or resumed work, and memory-bound rows
    for level in ("znver5", "sse2"):
        yield "square_f", level, 65536, 1, BYTES, 0.0, "stock"
        for n in (16, 64, 768):
            yield "from", level, n, 24576 // n, BYTES, 0.5, "stock"
        yield "sum_d", level, 768, 43690, BYTES, 0.0, "stock"
        yield "square_i", level, 768, 43690, SMALL, 0.0, "stock"


def bind_kernels(path):
    lib = ct.CDLL(str(path.resolve()))
    size, real = ct.c_size_t, ct.c_double
    word, ptr = ct.c_uint32, ct.c_void_p
    lib.reduce_inputs.argtypes = [ptr, size, ct.c_int, word]
    lib.reduce_inputs.restype = None
    head = [ct.c_char_p, ct.c_int, ct.c_int, ptr, ptr]
    lib.reduce_measure.argtypes = [*head, word, word, real, ptr, size]
    lib.reduce_measure.restype = ct.c_uint64
    return lib


def kernel(session, lib, label, seed, cell):
    loop, level, trips, rows, kind, start, base = cell
    n = trips * WIDTH.get(loop, 1)
    a, b = Buffer(n * rows), Buffer(n * rows)
    lib.reduce_inputs(a.ptr, n * rows, kind, seed)
    lib.reduce_inputs(b.ptr, n * rows, kind, seed + 1)
    out, want = Buffer(8 * rows), Buffer(8 * rows)

    def call(level, arm, to, reps):
        t = lib.reduce_measure(
            loop.encode(), level, arm, a.ptr, b.ptr, n, rows, start, to.ptr, reps
        )
        if not t:
            raise ValueError(f"no build {arm} of {loop}")
        return t

    # The SSE2 build of stock Clang is the reference for every arm.
    call(0, 0, want, 1)
    run(
        session,
        label,
        seed,
        f"{loop}-{level}-{trips}x{rows}",
        digest(bytes(a.view) + bytes(b.view)),
        want.view,
        out,
        base,
        lambda arm, reps: call(LEVELS[level], ARMS[arm], out, reps),
        trips * rows,
    )


# (metric, components, rows, input kind)
KNN_CELLS = (
    ("l2", 768, 20000, "unit"),
    ("l2", 384, 40000, "full"),
    ("cosine", 768, 20000, "full"),
    ("cosine", 1536, 10000, "full"),
)


def bind_query(path):
    lib = ct.CDLL(str(path.resolve()))
    lib.knn_open.argtypes = [ct.c_int, ct.c_int, ct.c_char_p, ct.c_int, ct.c_uint64]
    lib.knn_open.restype = ct.c_void_p
    lib.knn_close.argtypes = [ct.c_void_p]
    lib.knn_close.restype = None
    lib.knn_measure.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t]
    lib.knn_measure.restype = ct.c_uint64
    return lib


def query(session, libs, alt, seed, cell):
    metric, dim, rows, kind = cell
    tables = {
        key: lib.knn_open(dim, rows, metric.encode(), kind == "full", seed)
        for key, lib in libs.items()
    }
    out, want = Buffer(10 * 20 * 16), Buffer(10 * 20 * 16)

    def call(level, arm, to, reps):
        return libs[level, arm].knn_measure(tables[level, arm], to.ptr, reps)

    call("avx2", "stock", want, 1)
    source = digest(f"{metric} {dim} {rows} {kind} {seed}".encode())
    for level in KNN_LEVELS:
        for base in ("stock", "gcc"):
            run(
                session,
                f"bench-knn{alt}",
                seed,
                f"{metric}-{dim}-{kind}-{level}",
                source,
                want.view,
                out,
                base,
                lambda arm, reps, level=level: call(level, arm, out, reps),
                10,
            )
    for key, lib in libs.items():
        lib.knn_close(tables[key])


def run(session, label, seed, name, source, want, out, base, measure, units):
    if session is None:
        for arm in (base, "exact"):
            out.view[:] = bytes(255 - x for x in want)
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{label} {name} {arm} seed {seed}: outputs differ")
    else:
        session.pair(
            label, seed, name, source, want, out, base, "exact", measure, units=units
        )


def fresh(paths):
    """Copy each library once per seed.

    The physical pages of a loaded file can cost an instruction-cache miss on
    every call. They stay with the file, so one file repeats the accident in
    every process. Returns {(stem, seed): path}.
    """
    shutil.rmtree(FRESH, ignore_errors=True)
    FRESH.mkdir()
    copies = {}
    for path in paths:
        for seed in SEEDS:
            to = FRESH / f"{path.stem}-s{seed}.so"
            with to.open("xb") as f:
                f.write(path.read_bytes())
                f.flush()
                os.fsync(f.fileno())
            copies[path.stem, seed] = to
    return copies


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("kernels", "knn"))
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    libs = KERNEL_LIBS if a.suite == "kernels" else KNN_LIBS
    copies = fresh(libs)
    session = None
    if a.out:
        session = Session(a.out, a.cpu, list(copies.values()), a.exploratory)
        session.metadata["artifacts"] = {
            f.name: digest(f.read_bytes())
            for f in [BUILD / "ExactReduce.so", *sorted(BUILD.glob(
                "reduce-*.o" if a.suite == "kernels" else "knn-*.o"))]
        }  # fmt: skip
    if a.suite == "kernels":
        for path in libs:
            for seed in SEEDS:
                lib = bind_kernels(copies[path.stem, seed])
                for cell in kernel_cells():
                    kernel(session, lib, path.stem, seed, cell)
    else:
        for alt in ("", "-alt"):
            for seed in SEEDS:
                tables = {
                    (level, build): bind_query(
                        copies[f"bench-knn-{build}-{level}{alt}", seed]
                    )
                    for level in KNN_LEVELS
                    for build in KNN_BUILDS
                }
                for cell in KNN_CELLS:
                    query(session, tables, alt, seed, cell)
    if session:
        session.finish()
    else:
        print(f"{a.suite}: every output matches the stock build")


if __name__ == "__main__":
    main()
