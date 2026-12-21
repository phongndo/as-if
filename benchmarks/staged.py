"""AVX-512 reciprocal of a rounded square root, see staged-plan.md."""

import argparse
import ctypes as ct
import subprocess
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


LATE_LIBS = (Path("build/bench-late.so"), Path("build/bench-late-alt.so"))
LATE_CASES = tuple(case for case in CASES if case[0] != "chain") + (
    ("offset", 4096, 0, "map"),
    ("subnormals", 4096, 6, "map"),
    ("chain", 4096, 0, "chain"),
    ("force", 4096, 5, "force"),
)


def third(name):
    yield "stock", "late"
    yield "gcc", "late"
    if name in ("hot", "wide", "stream"):
        yield "native", "late"


LIFT_LIBS = (Path("build/bench-lift.so"), Path("build/bench-lift-alt.so"))
DENSITIES = (
    ("hot", 0),
    ("subnormals", 6),
    ("rare", 7),
    ("scattered", 8),
    ("cluster", 9),
)
LIFT_CASES = (
    tuple((name, 4096, variant, "map") for name, variant in DENSITIES)
    + tuple(("sqrt" + name, 4096, variant, "root") for name, variant in DENSITIES)
    + tuple(case for case in CASES if case[0] in ("mixed", "unit"))
)


def fourth(name):
    if name.startswith("sqrt"):
        yield "native", "lift"
        return
    for before in ("native", "fixup"):
        if name not in ("unit", "mixed"):
            for after in ("lift", "subtract", "scale", "combined", "adaptive"):
                yield before, after
        if name in ("hot", "unit", "mixed"):
            yield before, "masked"


def census(buf):
    small = [0 < w < 0x00800000 for w in buf.view.cast("I")]
    return [sum(small), sum(any(small[i : i + 16]) for i in range(0, len(small), 16))]


def run(session, library, label, seed, case, pairs, reference_arm):
    name, n, variant, operation = case
    if n % 16 and operation != "map":
        raise ValueError("incomplete vector")
    length = n * {"normalize": 3, "force": 4}.get(operation, 1)
    size = 4 * {"force": 3 * n, "chain": 1, "depend": 16}.get(operation, length)
    offset = 4 if name == "offset" else 0
    source, dst, reference = (
        Buffer(4 * length, offset),
        Buffer(size, offset),
        Buffer(size, offset),
    )
    fill = library.inputs
    fill.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_int]
    fill.restype = None
    fill(source.ptr, length, seed, variant)
    identity = digest(source.view)
    if pairs is fourth:
        counts = census(source)
        if session is not None:
            table = session.metadata.setdefault("tiny_lanes_vectors", {})
            if table.setdefault(f"{name}-s{seed}", counts) != counts:
                raise ValueError("different input distribution across layouts")
        else:
            print(label, name, seed, counts)
    timer = library.measure
    timer.argtypes = [ct.c_void_p] * 3 + [ct.c_size_t] * 2
    timer.restype = ct.c_uint64

    def measure(arm, reps, out=dst):
        if arm == "dual" and n % 32:
            raise ValueError("incomplete vector pair")
        kernel = getattr(library, f"{arm}_{operation}")
        return timer(kernel, source.ptr, out.ptr, n, reps)

    reference.clear(0xAA)
    measure(reference_arm, 1, reference)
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
    trial = parser.add_mutually_exclusive_group()
    trial.add_argument("--inverse", action="store_true")
    trial.add_argument("--late", action="store_true")
    trial.add_argument("--lift", action="store_true")
    args = parser.parse_args()
    libs, cases, pairs = (
        (INVERSE_LIBS, INVERSE_CASES, second)
        if args.inverse
        else (LIBS, CASES, comparisons)
    )
    reference = "native"
    if args.late:
        libs, cases, pairs = LATE_LIBS, LATE_CASES, third
        reference = "stock"
    if args.lift:
        libs, cases, pairs = LIFT_LIBS, LIFT_CASES, fourth
    if args.out and args.cpu is None:
        parser.error("supply --cpu")
    session = Session(args.out, args.cpu, libs, False) if args.out else None
    if session and args.late:
        session.metadata["gcc"] = subprocess.check_output(
            ["gcc", "--version"], text=True
        ).splitlines()[0]
        session.metadata["artifacts"] = {
            p.name: digest(p.read_bytes())
            for p in [
                Path("build") / name
                for name in (
                    "AsIf.so",
                    "up-stock.ll",
                    "up-late.ll",
                    "up-stock.o",
                    "up-late.o",
                    "up-gcc.o",
                    "up-clang.o",
                )
            ]
        }
    for path in libs:
        lib = ct.CDLL(str(path.resolve()))
        for seed in SEEDS:
            for case in cases:
                run(session, lib, path.stem, seed, case, pairs, reference)
        if not session:
            print(f"{path} matched every case")
    if session:
        session.finish()


if __name__ == "__main__":
    main()
