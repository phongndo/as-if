"""Time LinRec on recurrence kernels and on recovery of a SQLite database.

See lin-rec-plan.md. --check compares every output without timing.
"""

import argparse
import ctypes as ct
from pathlib import Path

from fresh import fresh_libraries, up_to_date
from same_code import controls
from trial import Buffer, Session, digest

BUILD = Path("build")
FRESH = BUILD / "fresh-linrec"
SEEDS = (11, 29, 47)
KERNEL_LIBS = [BUILD / "bench-linrec.so", BUILD / "bench-linrec-alt.so"]
LEVELS = {"sse2": 0, "avx2": 1, "znver5": 2}
ARMS = {"stock": 0, "pass": 1, "gcc": 2, "hand": 3}
WAL_BUILDS = {
    "sse2": ("stock", "pass", "gcc"),
    "avx2": ("stock", "pass", "gcc", "hand"),
    "znver5": ("stock", "pass", "gcc", "hand"),
}
WAL_LIBS = [
    BUILD / f"bench-wal-{b}-{t}{alt}.so"
    for alt in ("", "-alt")
    for t, builds in WAL_BUILDS.items()
    for b in builds
]
HANDS = ("sum8", "sum16", "sum32", "sum64", "adler", "wal", "poly31")
LOOPS = (
    *("sum8", "sum16", "sum32", "sum64", "first32", "horner", "lcg32"),
    *("adler", "adler16", "fletcher4", "wal", "poly31", "rolling"),
)
# Where a block could cost more than the loop: products of 64-bit words, eight
# coupled states, a product in each step of a scan, and rows of a few digits.
RISKS = ("digits", "poly64", "cascade32", "cascade64", "horner8", "horner64", "lcg64")
STORES = {*LOOPS[:7], "horner8", "horner64", "lcg64"}
WIDTH = {"sum16": 2, "sum64": 8, "poly64": 8, "horner64": 8, "lcg64": 8}
WIDTH |= dict.fromkeys(("sum32", "first32", "horner", "lcg32", "fletcher4", "wal"), 4)
WIDTH |= {"cascade32": 4, "cascade64": 4}
SIZES = (4, 8, 16, 24, 32, 33, 48, 64, 100, 128, 256, 1024, 4096)
SHORT = (4, 8, 9, 12, 16, 17, 19, 24, 32, 33, 48, 64, 65, 128, 1024)


def kernel_cells():
    """(loop, level, elements, rows, baseline)."""

    def rows(loop, n):
        return max(1, 16384 // (n * WIDTH.get(loop, 1)))

    for level in ("avx2", "znver5", "sse2"):
        for loop in LOOPS:
            for n in SIZES:
                yield loop, level, n, rows(loop, n), "stock"
            yield loop, level, 1024, rows(loop, 1024), "gcc"
            if loop in HANDS and level != "sse2":
                for n in (256, 1024):
                    yield loop, level, n, rows(loop, n), "hand"
        for loop in RISKS:
            for n in SHORT:
                yield loop, level, n, rows(loop, n), "stock"
    # Limited by memory
    for loop in ("sum32", "sum64", "adler", "wal"):
        n = (32 << 20) // WIDTH.get(loop, 1)
        yield loop, "znver5", n, 1, "stock"


PARTS = {"kernels": 18, "wal": 6}


def plan(suite, part=None):
    """Link orders with their cells: those of one part, or all."""
    cells = list(kernel_cells()) if suite == "kernels" else list(WAL_CELLS)
    if part is None:
        return [("", cells), ("-alt", cells)]
    each = PARTS[suite] // 2
    alt, piece = divmod(part, each)
    n = len(cells)
    return [(("", "-alt")[alt], cells[n * piece // each : n * (piece + 1) // each])]


def bind_kernels(path):
    lib = ct.CDLL(str(path.resolve()))
    size, ptr = ct.c_size_t, ct.c_void_p
    lib.linrec_inputs.argtypes = [ptr, size, ct.c_uint32]
    lib.linrec_inputs.restype = None
    head = [ct.c_char_p, ct.c_int, ct.c_int, ptr, ptr]
    lib.linrec_measure.argtypes = [*head, size, size, size, size]
    lib.linrec_measure.restype = ct.c_uint64
    return lib


def kernel(session, lib, label, seed, cell):
    loop, level, n, rows, base = cell
    stride = n * WIDTH.get(loop, 1)
    size = 8 * rows + (stride * rows if loop in STORES else 0)
    a, out, want = Buffer(stride * rows), Buffer(size), Buffer(size)
    lib.linrec_inputs(a.ptr, stride * rows, seed)

    def call(level, arm, to, reps):
        t = lib.linrec_measure(
            loop.encode(), level, arm, a.ptr, to.ptr, n, stride, rows, reps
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
        f"{loop}-{level}-{n}x{rows}",
        digest(bytes(a.view)),
        want.view,
        out,
        base,
        lambda arm, reps: call(LEVELS[level], ARMS[arm], out, reps),
        n * rows,
    )


# (page size, rows, bytes in a row)
WAL_CELLS = ((4096, 16000, 3500), (1024, 40000, 800), (16384, 4000, 14000))


def declined():
    """The loops, as `loop-level`, that the pass leaves as stock Clang compiles them."""
    return [
        f"{loop}-{level}"
        for level, tag in zip(LEVELS, ("v1", "v3", "v5"), strict=True)
        for loop in controls(
            BUILD / f"linrec-stock-{tag}.o",
            BUILD / f"linrec-pass-{tag}.o",
            {x: (f"{x}_stock_{tag}", f"{x}_pass_{tag}") for x in (*LOOPS, *RISKS)},
        )
    ]


def bind_wal(path):
    lib = ct.CDLL(str(path.resolve()))
    text, size, ptr = ct.c_char_p, ct.c_size_t, ct.c_void_p
    lib.wal_make.argtypes = [text, ct.c_int, ct.c_int, ct.c_int, ct.c_uint32]
    lib.wal_make.restype = ct.c_int
    lib.wal_rows.argtypes = [text, ptr]
    lib.wal_rows.restype = None
    lib.wal_measure.argtypes = [text, ptr, size]
    lib.wal_measure.restype = ct.c_uint64
    return lib


def recovery(session, libs, alt, seed, cell):
    page, count, size = cell
    path = FRESH / f"wal-{page}{alt}-s{seed}.db"
    first = libs["sse2", "stock"]
    if bad := first.wal_make(str(path).encode(), page, count, size, seed):
        raise ValueError(f"wal.c line {bad}")
    log = Path(f"{path}-wal")
    source = digest(log.read_bytes())
    # Every build must recover every row, also when the log is damaged.
    for damaged in (False, True):
        if damaged:
            data = bytearray(log.read_bytes())
            data[len(data) * 3 // 5] ^= 1
            log.write_bytes(data)
        rows = {}
        for key, lib in libs.items():
            got = Buffer(16)
            lib.wal_rows(str(path).encode(), got.ptr)
            rows[key] = tuple(memoryview(got.view).cast("q"))
        found = {r[0] for r in rows.values()}
        if len(set(rows.values())) != 1 or (found == {count}) == damaged:
            raise ValueError(f"builds recover different rows: {rows}")
        if damaged:
            data[len(data) * 3 // 5] ^= 1
            log.write_bytes(data)
    if digest(log.read_bytes()) != source:
        raise ValueError("the log changed")
    out, want = Buffer(8), Buffer(8)

    def call(key, to, reps):
        return libs[key].wal_measure(str(path).encode(), to.ptr, reps)

    call(("sse2", "stock"), want, 1)
    for level, builds in WAL_BUILDS.items():
        for base in builds:
            if base != "pass":
                run(
                    session,
                    f"bench-wal{alt}",
                    seed,
                    f"recover-{page}-{level}",
                    source,
                    want.view,
                    out,
                    base,
                    lambda arm, reps, level=level: call((level, arm), out, reps),
                    log.stat().st_size,
                )
    for name in (path, log, Path(f"{path}-shm")):
        name.unlink(missing_ok=True)


def run(session, label, seed, name, source, want, out, base, measure, units):
    if session is None:
        for arm in (base, "pass"):
            out.view[:] = bytes(255 - x for x in want)
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{label} {name} {arm} seed {seed}: outputs differ")
    else:
        session.pair(
            label, seed, name, source, want, out, base, "pass", measure, units=units
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("kernels", "wal"))
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if a.part is not None and not 0 <= a.part < PARTS[a.suite]:
        p.error("no such part")
    todo = plan(a.suite, a.part)
    libs = [
        f
        for f in (KERNEL_LIBS if a.suite == "kernels" else WAL_LIBS)
        if any(f.stem.endswith("-alt") == bool(alt) for alt, _ in todo)
    ]
    copies = fresh_libraries(up_to_date(libs), SEEDS, directory=FRESH)
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = {
            f.name: digest(f.read_bytes())
            for f in [BUILD / "LinRec.so", *sorted(BUILD.glob(
                "linrec-*.o" if a.suite == "kernels" else "wal-*.o"))]
        }  # fmt: skip
        if a.suite == "kernels":
            session.metadata["controls"] = declined()
    for alt, cells in todo:
        for seed in SEEDS:
            if a.suite == "kernels":
                path = BUILD / f"bench-linrec{alt}.so"
                lib = bind_kernels(copies.path(path, seed))
                for cell in cells:
                    kernel(session, lib, path.stem, seed, cell)
            else:
                builds = {
                    (level, b): bind_wal(
                        copies.path(BUILD / f"bench-wal-{b}-{level}{alt}.so", seed)
                    )
                    for level, names in WAL_BUILDS.items()
                    for b in names
                }
                for cell in cells:
                    recovery(session, builds, alt, seed, cell)
    if session:
        session.finish()
    else:
        print(f"{a.suite}: every output matches the stock build")


if __name__ == "__main__":
    main()
