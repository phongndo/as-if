"""Paired quotient-filter trials, including runtime threshold setup."""

import argparse
import ctypes as ct
import hashlib
import math
import struct
from pathlib import Path

from trial import Buffer, Session, digest

LAYOUTS = ("main", "alt")
SEEDS = (11, 29, 47)
BUILDS = tuple(Path(f"build/bench-quotient-{layout}.so") for layout in LAYOUTS)
PASSES = ("stock", "wide", "split", "mixed", "fused")
SUITES = (
    "power",
    "decimal",
    "difference",
    "runtime",
    "near",
    "mixed",
    "tiny",
    "size",
    "stream",
)
LITERALS = {
    "half": 0.5,
    "one": 1.0,
    "decimal3": 0.3,
    "ext": 0.3,
    "rpn": 0.7,
    "dh": 0.5,
    "du": 1.0,
    "dext": math.nextafter(0.5, 1.0),
}
DELTAS = ("dh", "du", "dext")
ROWS = {"row": 0.3, "proposal": 0.7, "halfr": 0.5, "unit": 1.0, "fallback": 2.0**-1074}


def threshold(w, key):
    c = ROWS[key] if key in ROWS else LITERALS[key]
    if w == 32 and key == "decimal3":
        (c,) = struct.unpack("<f", struct.pack("<f", c))
    return c


def words(w, c):
    (u,) = struct.unpack("<Q", struct.pack("<d", c))
    if w == 64:
        return u, u
    try:
        raw = struct.pack("<f", c)
    except OverflowError:
        raw = struct.pack("<f", math.copysign(math.inf, c))
    (cut,) = struct.unpack("<I", raw)
    if c > 0 and struct.unpack("<f", raw)[0] > c:
        cut -= 1
    return u, cut


def matrix(suite, width):
    """Yield length, input kind, threshold/operation, baseline and candidate."""
    single = width == 32
    kind = {"near": 1, "mixed": 2, "tiny": 3}.get(suite, 0)
    hot = 2048
    if suite == "power":
        for k in ("half", "one"):
            yield hot, kind, k, "stock", "wide"
    if suite == "decimal":
        for k in ("decimal3", "ext", "rpn") if single else ("decimal3",):
            for name in ("wide", "split", "mixed") if single else ("split", "mixed"):
                yield hot, kind, k, "stock", name
    if suite == "difference":
        for k in DELTAS if single else DELTAS[:2]:
            for first, second in [
                ("stock", "fused"),
                ("stock", "wide"),
                ("wide", "fused"),
            ]:
                yield hot, kind, k, first, second
    if suite == "runtime":
        for k in ("row", "proposal") if single else ("row",):
            for name in (("floor", "wide") if single else ()) + (
                "split",
                "mixed",
                "checked",
                "simd",
            ):
                yield hot, kind, k, "stock", name
            yield hot, kind, k, "simd", "group"
            if single:
                yield hot, kind, k, "simd", "floored"
                yield hot, kind, k, "floored", "group"
        for k in ("halfr", "unit", "fallback"):
            yield hot, kind, k, "stock", "mixed"
    if suite in ("near", "mixed", "tiny", "size", "stream"):
        sizes = {"size": [7, 257, 65539], "stream": [8388608]}.get(suite, [hot])
        for n in sizes:
            yield n, kind, "half", "stock", "wide"
            yield n, kind, "decimal3", "stock", "mixed"
            if single:
                yield n, kind, "decimal3", "stock", "wide"
            yield n, kind, "dh", "stock", "fused"
            yield n, kind, "row", "simd", "group"


def function(lib, w, key, name):
    suffix = f"row{w}" if key in ROWS else f"filter{w}_{key}"
    return getattr(lib, f"{name}_{suffix}")


def api(lib):
    lib.quotient_inputs.argtypes = (
        [ct.c_uint]
        + [ct.c_void_p] * 3
        + [ct.c_size_t]
        + [ct.c_uint64] * 2
        + [ct.c_uint, ct.c_int, ct.c_int]
    )
    lib.quotient_inputs.restype = None
    for w in (32, 64):
        fn = getattr(lib, f"time{w}")
        fn.argtypes = [ct.c_void_p] * 4 + [ct.c_size_t, ct.c_double, ct.c_size_t]
        fn.restype = ct.c_uint64
    return lib


def run(session, lib, layout, suite, seed, width, spec):
    n, kind, key, base, opt = spec
    t = threshold(width, key)
    bits, cut = words(width, t)
    size = n * (width // 8)
    off = width // 8 if suite == "size" else 0
    x, y = Buffer(size, off), Buffer(size, off)
    expected, dest = Buffer(n), Buffer(n, 3 if off else 0)
    lib.quotient_inputs(
        width, x.ptr, y.ptr, expected.ptr, n, bits, cut, seed, kind, key in DELTAS
    )

    def identity():
        h = hashlib.sha256(struct.pack("<Q", bits))
        h.update(x.view)
        h.update(y.view)
        return h.hexdigest()

    timer = getattr(lib, f"time{width}")
    funcs = {name: function(lib, width, key, name) for name in (base, opt)}

    def measure(name, reps):
        return timer(funcs[name], x.ptr, y.ptr, dest.ptr, n, t, reps)

    label = f"{suite}-f{width}-{n}-{key}"
    source = identity()
    if session:
        session.pair(
            layout,
            seed,
            label,
            source,
            expected.view,
            dest,
            base,
            opt,
            measure,
            units=n,
        )
    else:
        for name in funcs:
            dest.clear(0xA5)
            measure(name, 1)
            if dest.view != expected.view:
                i = next(i for i in range(n) if dest.view[i] != expected.view[i])
                raise ValueError(f"{label} {seed} {layout} {name} mismatch at {i}")
    if identity() != source:
        raise ValueError(f"{label}: input changed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--suite", choices=SUITES)
    group.add_argument("--check", action="store_true")
    p.add_argument("--cpu", type=int)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    session = None
    if args.suite:
        if args.cpu is None or not args.out:
            p.error("use --out and --cpu")
        session = Session(args.out, args.cpu, BUILDS, False)
        files = [
            "AsIf.so",
            "quotient-input.ll",
            "quotient-runtime.o",
            "quotient-simd.o",
            "quotient-clock.o",
            *(f"quotient-{m}.{e}" for m in PASSES for e in ("ll", "o")),
        ]
        session.metadata.update(
            suite=args.suite,
            clock="CLOCK_MONOTONIC_RAW",
            artifacts={
                name: digest((Path("build") / name).read_bytes()) for name in files
            },
        )
    for suite in SUITES if args.check else [args.suite]:
        for layout, path in zip(LAYOUTS, BUILDS, strict=True):
            lib = api(ct.CDLL(str(path.resolve())))
            for width in (32, 64):
                for seed in SEEDS:
                    for spec in matrix(suite, width):
                        run(session, lib, layout, suite, seed, width, spec)
        if args.check:
            print(
                f"quotient: {suite} passed, two layouts and all three seeds", flush=True
            )
    if session:
        session.finish()


if __name__ == "__main__":
    main()
