"""Shared binary32 cutoff trial. See shifted-plan.md."""

import argparse
import ctypes as ct
from array import array
from bisect import bisect_right
from pathlib import Path

from trial import Buffer, Session, command, digest

LIBS = (Path("build/bench-shift.so"), Path("build/bench-shift-alt.so"))
SEEDS = (11, 29, 47)
CASES = (("full", 262144), ("tiny", 64), ("panel", 256), ("tile", 4096), ("raw", 259))
ARMS = ("offsets", "queries", "keys", "search", "permute", "reuse")
PAIRS = [("offsets", arm) for arm in ARMS[1:]] + [("queries", "permute")]
NETWORK = (Path("build/bench-network.so"), Path("build/bench-network-alt.so"))
SECOND_CASES = (*CASES, ("pair", 128), ("half", 512), ("chunk", 1024), ("same", 256))
SECOND_ARMS = ("offsets", "permute", "network", "ordered")
SECOND_PAIRS = [("offsets", arm) for arm in SECOND_ARMS[1:]] + [
    ("network", "ordered"),
    ("permute", "ordered"),
]
COMPILERS = tuple(
    Path(f"build/bench-rank-{cc}{suffix}.so")
    for cc in ("clang", "gcc")
    for suffix in ("", "-alt")
)
THIRD_CASES = tuple((case, n) for case, n in SECOND_CASES if n not in (512, 1024))
THIRD_ARMS = ("offsets", "lanes", "packmask", "twoheap", "plain", "ordered")
THIRD_PAIRS = [(arm, "ordered") for arm in THIRD_ARMS[:-1]] + [("offsets", "packmask")]
LEVELS = tuple(Path(str(p).replace("bench-rank", "bench-levels")) for p in COMPILERS)
FOURTH_ARMS = ("ordered", "twoheap", "direct", "shuffled", "pivots", "upper")
FOURTH_PAIRS = [
    ("ordered", "shuffled"),
    ("twoheap", "direct"),
    ("direct", "shuffled"),
    ("shuffled", "pivots"),
    ("shuffled", "upper"),
    ("direct", "pivots"),
    ("direct", "upper"),
]
PARAMS = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_void_p]
ARM = ct.CFUNCTYPE(None, *PARAMS)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def integer_counts(source):
    """Exact comparison in units of half the least subnormal.

    Integer edges retain their strictness before binary search. No
    arithmetic on the encoded floats and no FMA or key conversion.
    """
    inf = 1 << 500

    def value(u):
        e, f = divmod(u & 0x7FFFFFFF, 1 << 23)
        if e == 255:
            if f:
                return None
            return -inf if u >> 31 else inf
        mag = ((1 << 23) + f) << (e - 1) if e else f
        return -mag if u >> 31 else mag

    words = array("I")
    words.frombytes(source)
    require(
        words.itemsize == 4 and len(words) >= 64 and 4 * len(words) == len(source),
        "incorrect word extent",
    )
    exp = value(0xBF317217) + value(0xBF317216)
    log = value(0x3EBC5AB2) + value(0x3EBC5AB3)
    thresholds = []
    for u in words[:64]:
        y = value(u)
        if y is None or y == inf:
            continue
        if y == -inf:
            thresholds.extend([-2 * inf + 1] * 2)
        else:
            thresholds.extend([2 * y + exp, 2 * y + log + 1])
    thresholds.sort()
    return array(
        "I",
        (
            0 if (x := value(u)) is None else bisect_right(thresholds, 2 * x)
            for u in words
        ),
    ).tobytes()


class Library(ct.CDLL):
    arms: tuple[str, ...]


def load(path, arms):
    lib = Library(str(path.resolve()))
    lib.arms = arms
    lib.same_heap.argtypes = [ct.c_void_p]
    lib.same_heap.restype = ct.c_int
    lib.environment.argtypes = []
    lib.environment.restype = ct.c_int
    require(lib.environment() == 1, "expected RN-even, gradual, masked exceptions")
    lib.prepare.argtypes = [ct.c_void_p, ct.c_void_p]
    lib.prepare.restype = None
    lib.inputs.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_int]
    lib.inputs.restype = None
    lib.measure.argtypes = [ct.c_void_p, *PARAMS, ct.c_size_t]
    lib.measure.restype = ct.c_uint64
    for name in (*lib.arms, "reference"):
        arm = getattr(lib, name)
        arm.argtypes = PARAMS
        arm.restype = None

    counted = []

    @ARM
    def callback(_src, _dst, n, _heap):
        counted.append(n)

    for reps in (1, 7, 387):
        counted.clear()
        lib.measure(callback, None, None, 259, None, reps)
        require(counted == [259] * reps, "wrong repetition count")
    return lib


def fixture(lib, name, n, seed):
    raw = name == "raw"
    source = Buffer(4 * n, 4 if raw else 0)
    lib.inputs(source.ptr, n, seed, int(raw))
    if name == "same":
        source.view[:] = bytes(source.view[:4]) * n
    if name == "full" and seed == 11:
        require(
            digest(source.view)
            == "088552f831164055424a6e29159ae5b6387f5ed6cd045f1be23647eb87fdf9fa",
            "different Vulkan input",
        )
    return source


def verify(lib, src, expected, offset=0):
    n = len(src.view) // 4
    require(len(expected) == 4 * n, "invalid reference length")
    require(lib.same_heap(src.ptr) == 1, "unequal tables")
    heap = Buffer(512)
    lib.prepare(src.ptr, heap.ptr)
    frozen = (digest(src.view), digest(heap.view))
    dst = Buffer(len(expected) + 64, offset)
    for method in (*lib.arms, "reference"):
        dst.clear(0xCC)
        getattr(lib, method)(src.ptr, dst.ptr, n, heap.ptr)
        if dst.view[: 4 * n] != expected:
            i = next(i for i, v in enumerate(expected) if dst.view[i] != v) // 4
            raise ValueError(f"{method} wrong row {i} of {n}")
        require(dst.view[4 * n :] == b"\xcc" * 64, f"{method} wrote past end")
        require(
            frozen == (digest(src.view), digest(heap.view)), f"{method} changed inputs"
        )


def extras(lib):
    # A difference of 0 satisfies just the negative cutoff. A difference
    # of +1 satisfies both. Spacing four keeps other offsets clear.
    src = Buffer(4 * (64 + 129))
    y = [4 * (i - 32) for i in range(64)]
    x = [y[0] - 1] + [a + delta for a in y for delta in (0, 1)]
    src.view[:] = array("f", y + x).tobytes()
    ranks = array("I", [*range(1, 129, 2), *range(129)]).tobytes()
    require(integer_counts(src.view) == ranks, "incorrect rank oracle")
    verify(lib, src, ranks)
    # Construct little-endian words whose first query has count 72.
    # array("I", byte_view) would silently interpret one integer per byte.
    probe = fixture(lib, "raw", 128, 47)
    expected = integer_counts(probe.view)
    require(
        len(expected) == 512 and expected[:4] == b"H\x00\x00\x00", "word interpretation"
    )
    try:
        verify(lib, probe, expected[:-4])
    except ValueError as error:
        if str(error) != "invalid reference length":
            raise
    else:
        raise ValueError("accepted truncated reference")
    for pad in range(16):
        n = 128 + pad
        src = fixture(lib, "raw", n, 47)
        verify(lib, src, integer_counts(src.view), 4)
        word = [
            0,
            1 << 31,
            0x7F800000,
            0xFF800000,
            0x7F800001,
            0xFF800001,
            0x3F317217,
            0xBEBC5AB2,
        ][pad % 8]
        src.view[:256] = array("I", [word] * 64).tobytes()
        verify(lib, src, integer_counts(src.view))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--out", type=Path)
    parser.add_argument("--cpu", type=int, default=14)
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument("--network", action="store_true")
    variant.add_argument("--compilers", action="store_true")
    variant.add_argument("--levels", action="store_true")
    args = parser.parse_args()
    libs, arms, cases, pairs = LIBS, ARMS, CASES, PAIRS
    if args.network:
        libs, arms, cases, pairs = NETWORK, SECOND_ARMS, SECOND_CASES, SECOND_PAIRS
    if args.compilers:
        libs, arms, cases, pairs = COMPILERS, THIRD_ARMS, THIRD_CASES, THIRD_PAIRS
    if args.levels:
        libs, arms, cases, pairs = LEVELS, FOURTH_ARMS, THIRD_CASES, FOURTH_PAIRS
    libraries = {p: load(p, arms) for p in libs}
    fixtures = {}
    for label, lib in libraries.items():
        extras(lib)
        for name, n in cases:
            for seed in SEEDS:
                src = fixture(lib, name, n, seed)
                key = (name, seed)
                if key not in fixtures:
                    fixtures[key] = (src, integer_counts(src.view))
                source, expected = fixtures[key]
                require(src.view == source.view, "layout input mismatch")
                verify(lib, src, expected, 4 if name == "raw" else 0)
        print(label, "matched integer, scalar, layout, tail and repetition controls")
    if args.check:
        return
    session = Session(args.out, args.cpu, libs, False)
    if args.compilers or args.levels:
        session.metadata["gcc"] = command("gcc", "--version").splitlines()[0]
    session.metadata["artifacts"] = {
        str(p): digest(p.read_bytes())
        for p in (
            Path("benchmarks/shifted-plan.md"),
            Path("benchmarks/shifted.c"),
            Path("benchmarks/shifted.py"),
            Path("benchmarks/shifted_extra.h"),
            Path("benchmarks/trial.py"),
            Path("benchmarks/clock.h"),
            Path("Makefile"),
            Path("benchmarks/shifted_timer.c"),
            Path("benchmarks/shifted.mk"),
            Path("kernels/x86_64/shifted_rank.h"),
            Path("kernels/x86_64/shifted_sort.h"),
            Path("kernels/shifted_counts.h"),
        )
    }
    for label, lib in libraries.items():
        for (name, seed), (source, expected) in fixtures.items():
            run(session, lib, label.stem, name, seed, source, expected, pairs)
    session.finish()


def run(session, lib, label, name, seed, source, expected, pairs):
    n = len(expected) // 4
    dst = Buffer(4 * n, 4 if name == "raw" else 0)
    heap = Buffer(512)
    lib.prepare(source.ptr, heap.ptr)
    data, table = digest(source.view), digest(heap.view)

    def measure(arm, reps):
        return lib.measure(getattr(lib, arm), source.ptr, dst.ptr, n, heap.ptr, reps)

    for before, after in pairs:
        session.pair(
            label, seed, name, data, expected, dst, before, after, measure, units=n
        )
        require(
            data == digest(source.view) and table == digest(heap.view), "input mutation"
        )


if __name__ == "__main__":
    main()
