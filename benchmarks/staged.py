"""AVX-512 reciprocal of a rounded square root, see staged-plan.md."""

import argparse
import ctypes as ct
from pathlib import Path

from trial import Buffer, Session, digest

LIBS = (Path("build/bench-staged.so"), Path("build/bench-staged-alt.so"))
SEEDS = (11, 29, 47)
CASES = (
    ("hot", 4096, 0, "map"),
    ("short", 16, 0, "map"),
    ("tail", 259, 0, "map"),
    ("wide", 4096, 1, "map"),
    ("mixed", 4096, 2, "map"),
    ("fallback", 4096, 3, "map"),
    ("chain", 4096, 0, "depend"),
    ("unit", 4096, 4, "normalize"),
    ("stream", 1 << 24, 0, "map"),
)


def comparisons(name):
    yield "native", "checked"
    if name not in ("mixed", "fallback"):
        yield "native", "positive"
    if name in ("hot", "unit", "stream"):
        yield "source", "checked"


INVERSE_LIBS = (Path("build/bench-inverse.so"), Path("build/bench-inverse-alt.so"))
INVERSE_CASES = CASES + (("reciprocal", 4096, 0, "recip"), ("signed", 4096, 4, "recip"))


def second(name):
    yield "native", "fixup"
    if name == "hot":
        yield "native", "bias"
    if name in ("hot", "unit", "reciprocal", "signed"):
        yield "native", "dual"
    if name in ("hot", "unit", "reciprocal"):
        yield "native", "partial"
    if name in ("hot", "unit"):
        yield "source", "fixup"


def run(session, library, label, seed, case, pairs):
    name, n, variant, operation = case
    if n % 16 and operation != "map":
        raise ValueError("incomplete vector")
    length = n * (3 if operation == "normalize" else 1)
    size = 4 * (16 if operation == "depend" else length)
    source, dst, reference = Buffer(4 * length), Buffer(size), Buffer(size)
    fill = library.inputs
    fill.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_int]
    fill.restype = None
    fill(source.ptr, length, seed, variant)
    identity = digest(source.view)
    timer = library.measure
    timer.argtypes = [ct.c_void_p] * 3 + [ct.c_size_t] * 2
    timer.restype = ct.c_uint64

    def measure(arm, reps, out=dst):
        if arm == "dual" and n % 32:
            raise ValueError("incomplete vector pair")
        kernel = getattr(library, f"{arm}_{operation}")
        return timer(kernel, source.ptr, out.ptr, n, reps)

    reference.clear(0xAA)
    measure("native", 1, reference)
    for before, after in pairs(name):
        if session is None:
            for arm in (before, after):
                dst.clear(0x55)
                measure(arm, 1)
                if dst.view != reference.view:
                    raise ValueError(f"wrong result {label}/{name}/{seed}/{arm}")
        else:
            session.pair(
                label,
                seed,
                name,
                identity,
                reference.view,
                dst,
                before,
                after,
                measure,
                units=n,
            )
    if digest(source.view) != identity:
        raise ValueError("input changed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--check", action="store_true")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--inverse", action="store_true")
    args = parser.parse_args()
    libs, cases, pairs = (
        (INVERSE_LIBS, INVERSE_CASES, second)
        if args.inverse
        else (LIBS, CASES, comparisons)
    )
    if args.out and args.cpu is None:
        parser.error("supply --cpu")
    session = Session(args.out, args.cpu, libs, False) if args.out else None
    for path in libs:
        lib = ct.CDLL(str(path.resolve()))
        for seed in SEEDS:
            for case in cases:
                run(session, lib, path.stem, seed, case, pairs)
        if not session:
            print(f"{path} matched every case")
    if session:
        session.finish()


if __name__ == "__main__":
    main()
