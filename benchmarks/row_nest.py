"""Time RowNest on kernels, llama2.c, Darknet and R's k-means. See row-nest-plan.md.

--check compares every output without timing. Builds that round in another way than stock
Clang (GCC, ordered reductions, -Ofast, BLAS) are held to the bits of their own first run.
A session runs in parts, see parts.py.
"""

import argparse
import ctypes as ct
import os
from functools import cache
from itertools import groupby
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"

from fresh import fresh_libraries, up_to_date
from same_code import controls
from trial import Buffer, Session, digest

BUILD = Path("build")
FRESH = BUILD / "fresh-rownest"
SOURCES = BUILD / "rownest-sources"
SEEDS = (11, 29, 47)
STRICT = ("stock", "ordered", "gcc")

# --- Kernels -----------------------------------------------------------------------

DOUBLES = {"gemvd", "mixed", "horner"}
WIDTH = {"pearson": 1, "clampsum": 2} | dict.fromkeys(DOUBLES, 8)
WHOLE = {"fnv", "pearson", "clampsum"}
# These run over all shapes: floats, doubles, and distances with a running minimum.
MAIN = ("bias", "gemvd", "nearest")
SOME = (
    *("gemv", "llama", "l2", "mixed", "fir", "col", "product", "horner", "ema"),
    *("back", "two", "counted", "fnv", "pearson", "clampsum"),
)
# Rows, columns, distance of rows
SHAPES = (
    *((64, 4, 4), (64, 8, 8), (64, 16, 16), (64, 32, 32)),  # short rows
    *((1, 256, 256), (2, 256, 256), (3, 256, 256), (4, 256, 256), (5, 16, 16), (7, 64, 64)),
    *((16, 16, 16), (17, 64, 64), (64, 64, 64), (31, 100, 100), (256, 256, 256)),
    *((64, 64, 1024), (256, 256, 1024), (128, 512, 4096)),  # powers of two
)  # fmt: skip
FEW = ((64, 8, 8), (64, 64, 64))
FAR = (2048, 8192, 8192)  # 64 MiB of floats


def kernel_cells():
    """(nest, level, shape, baseline)"""
    for level in ("v3", "v5"):
        for loop in MAIN:
            for shape in SHAPES:
                for base in STRICT:
                    yield loop, level, shape, base
        for loop in SOME:
            for shape in FEW:
                for base in STRICT:
                    yield loop, level, shape, base
    for loop in (*MAIN, *SOME):
        for shape in FEW:
            for base in ("stock", "gcc"):
                yield loop, "v1", shape, base
    for base in STRICT:
        yield "bias", "v5", FAR, base


def declined():
    """The nests, as `nest-level`, that the pass leaves as stock Clang compiles them."""
    return [
        f"{nest}-{level}"
        for level in ("v1", "v3", "v5")
        for nest in controls(
            BUILD / f"rownest-cases-stock-{level}.o",
            BUILD / f"rownest-cases-pass-{level}.o",
            {x: (f"{x}_stock_{level}", f"{x}_pass_{level}") for x in (*MAIN, *SOME)},
        )
    ]


def bind_kernels(path):
    lib = ct.CDLL(str(path.resolve()))
    size, ptr, long = ct.c_size_t, ct.c_void_p, ct.c_long
    lib.rownest_inputs.argtypes = [ptr, size, ct.c_int, ct.c_uint64]
    lib.rownest_inputs.restype = None
    lib.rownest_measure.argtypes = [
        *(ct.c_char_p, ptr, ptr, ptr, ptr, size, long, long, long, ct.c_uint64)
    ]
    lib.rownest_measure.restype = ct.c_uint64
    return lib


def kernels(session, lib, label, seed, cells):
    last = None
    for cell in cells:
        loop, level, shape, base = cell
        m, n, k = shape
        width = WIDTH.get(loop, 4)
        if (loop, shape) != last:
            last = loop, shape
            sizes = (
                max(m * k, m + n, 3 * n),
                n * m if loop == "product" else m + n,
                m * k if loop == "two" else m,
            )
            inputs = [Buffer(-(-s * width // 64) * 64) for s in sizes]
            for i, x in enumerate(inputs):
                kind = 0 if loop in WHOLE else 4 if loop == "mixed" else width
                lib.rownest_inputs(x.ptr, len(x.view), kind, 3 * seed + i)
            source = digest(b"".join(digest(x.view).encode() for x in inputs))
        out = width * {"nearest": 1, "product": 3 * m}.get(loop, m)

        def call(
            arm, to, reps, loop=loop, level=level, out=out, x=inputs, m=m, n=n, k=k
        ):
            name = f"{loop}-{arm}-{level}".encode()
            a, b, c = (p.ptr for p in x)
            t = lib.rownest_measure(name, a, b, c, to.ptr, out, m, n, k, reps)
            if not t:
                raise ValueError(f"no build {name}")
            return t

        steps = m * n * (3 if loop == "product" else 1)
        compare(session, label, seed, cell, source, out + 8, call, base, steps)


# --- Programs ----------------------------------------------------------------------

LEVELS = ("v3", "v5", "v1")
# Program and input: steps before the measurement, steps in it, levels, context builds
NETS = {
    ("llama2", "stories15M.bin"): (124, 8, LEVELS, ("ofast", "blas")),
    ("llama2", "stories110M.bin"): (8, 2, ("v3", "v5"), ("ofast",)),
    ("darknet", "rnn.cfg"): (16, 4, ("v3", "v5"), ("ofast",)),
}
CONTEXT = {"ofast": ("v3", "v5"), "blas": ("v5",)}
# Points, columns, centres
POINTS = (
    *((20000, 2, 3), (20000, 4, 8), (20000, 8, 16)),
    *((10000, 16, 32), (5000, 32, 100), (2000, 64, 256)),
)


def program_cells():
    """(program, input, level, baseline)"""

    def bases(level, context):
        return [*STRICT, *(b for b in context if level in CONTEXT[b])]

    for (program, file), (_, _, levels, context) in NETS.items():
        for level in levels:
            for base in bases(level, context):
                yield program, file, level, base
    for point in POINTS:
        for level in LEVELS:
            for base in bases(level, ("ofast",) if point[0] == 5000 else ()):
                yield "kmeans", point, level, base


@cache
def source_digest(path):
    return digest(path.read_bytes())


def nets(session, copies, alt, seed, cells, everything):
    for (program, file, level), group in groupby(cells, lambda c: c[:3]):
        path = SOURCES / file
        before, count, _, _ = NETS[program, file]
        group = list(group)
        libs, words = {}, set()
        for build in dict.fromkeys(["stock", "pass", *(c[3] for c in group)]):
            lib = ct.CDLL(str(copies.path(
                BUILD / f"bench-{program}-{build}-{level}{alt}.so", seed).resolve()))  # fmt: skip
            lib.nest_open.argtypes = [ct.c_char_p, ct.c_int, ct.c_int, ct.c_int]
            lib.nest_run.argtypes = [ct.c_void_p, ct.c_int, ct.c_int, ct.c_uint64]
            lib.nest_run.restype = ct.c_uint64
            words.add(lib.nest_open(str(path).encode(), before, count, everything))
            libs[build] = lib
        if len(words) != 1:
            raise ValueError(f"{program}: output sizes {words}")

        def call(arm, to, reps, libs=libs, count=count):
            return libs[arm].nest_run(to.ptr, count, everything, reps)

        for cell in group:
            compare(session, f"bench-{program}{alt}", seed, cell,
                    source_digest(path), 4 * min(words), call, cell[3], count)  # fmt: skip
        for lib in libs.values():
            lib.nest_close()


def clusters(session, copies, make, alt, seed, cells):
    for (n, p, k), group in groupby(cells, lambda c: c[1]):
        x = Buffer(8 * n * p)
        make(x.ptr, len(x.view), 8, seed)
        source = digest(x.view)
        size = 8 * k * p + 8 * k + 4 * n + 4 * k + 4
        for cell in group:

            def call(arm, to, reps, level=cell[2], n=n, p=p, k=k, x=x):
                lib = ct.CDLL(str(copies.path(
                    BUILD / f"bench-kmeans-{arm}-{level}{alt}.so", seed).resolve()))  # fmt: skip
                lib.nest_kmeans.argtypes = [
                    ct.c_void_p,
                    *[ct.c_int] * 3,
                    ct.c_void_p,
                    ct.c_uint64,
                ]
                lib.nest_kmeans.restype = ct.c_uint64
                return lib.nest_kmeans(x.ptr, n, p, k, to.ptr, reps)

            compare(session, f"bench-kmeans{alt}", seed, cell,
                    source, size, call, cell[3], n * p * k)  # fmt: skip


# --- Parts -----------------------------------------------------------------------------

# Where a new part of the programs begins. The costs differ, the parts take 21 to 37 s.
CUTS = (0, 4, 7, 12, 13, 16, 18, 28, 75, 79)
PARTS = {"kernels": 14, "programs": 2 * len(CUTS)}


def plan(suite, part=None):
    """Link orders with their comparisons: those of one part, or all."""
    cells = list(kernel_cells() if suite == "kernels" else program_cells())
    if part is None:
        return [("", cells), ("-alt", cells)]
    each, n = PARTS[suite] // 2, len(cells)
    if suite == "kernels":
        cuts = [n * i // each for i in range(each + 1)]
    else:
        cuts = [*CUTS, n]
    alt, piece = divmod(part, each)
    return [(("", "-alt")[alt], cells[cuts[piece] : cuts[piece + 1]])]


def title(cell):
    """The name of a comparison, without its baseline"""
    if cell[0] in (*MAIN, *SOME):
        loop, level, (m, n, k), _ = cell
        return f"{loop}-{level}-{m}x{n}" + (f"-by-{k}" if k != n else "")
    program, what, level, _ = cell
    if program == "kmeans":
        return "x".join(map(str, what)) + f"-{level}"
    return f"{Path(what).stem}-{level}"


# --- One comparison ------------------------------------------------------------------


def xor(a, b):
    return (int.from_bytes(a, "little") ^ int.from_bytes(b, "little")).to_bytes(
        len(a), "little"
    )


def compare(session, label, seed, cell, source, size, call, base, units):
    name, out = title(cell), Buffer(size)

    def once(arm):
        out.clear(0xA5)
        call(arm, out, 1)
        return bytes(out.view)

    want, own = once("stock"), once(base)
    if once("pass") != want:
        raise ValueError(f"{label} {name} seed {seed}: the pass changes the result")
    if session is None:
        return
    change = xor(own, want)

    def measure(arm, reps):
        time = call(arm, out, reps)
        if arm == base and own != want:
            out.view[:] = xor(out.view, change)
        return time

    stats = session.pair(
        label, seed, name, source, want, out, base, "pass", measure, units=units
    )
    stats["baseline_other_words"] = sum(
        change[i : i + 4] != bytes(4) for i in range(0, size - 3, 4)
    )


def libraries(suite, todo):
    if suite == "kernels":
        return [BUILD / f"bench-rownest{alt}.so" for alt, _ in todo]
    names = {
        f"bench-{c[0]}-{build}-{c[2]}{alt}.so"
        for alt, cells in todo
        for c in cells
        for build in ("stock", "pass", c[3])
    }
    # The first library of the kernels makes the points for k-means.
    return [BUILD / "bench-rownest.so", *(BUILD / n for n in sorted(names))]


def drive(session, suite, todo, copies, seeds):
    """Every comparison of a plan"""
    for alt, cells in todo:
        for seed in seeds:
            if suite == "kernels":
                path = BUILD / f"bench-rownest{alt}.so"
                lib = bind_kernels(copies.path(path, seed))
                kernels(session, lib, path.stem, seed, cells)
                continue
            make = bind_kernels(copies.path(BUILD / "bench-rownest.so", seed))
            points = [c for c in cells if c[0] == "kmeans"]
            others = [c for c in cells if c[0] != "kmeans"]
            nets(session, copies, alt, seed, others, int(session is None))
            clusters(session, copies, make.rownest_inputs, alt, seed, points)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("kernels", "programs"))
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
    seeds = SEEDS[:1] if a.check else SEEDS
    libs = up_to_date(libraries(a.suite, todo))
    copies = fresh_libraries(libs, seeds, directory=FRESH)
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = {
            f.name: digest(f.read_bytes())
            for f in [BUILD / "RowNest.so", *sorted(BUILD.glob("rownest-*.o"))]
        }
        if a.suite == "kernels":
            session.metadata["controls"] = declined()
    drive(session, a.suite, todo, copies, seeds)
    if session:
        session.finish()
    else:
        print(f"{a.suite}: every output of the pass matches the stock build")


if __name__ == "__main__":
    main()
