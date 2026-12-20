"""Measure narrow FMA lowering, see odd-plan.md."""

import argparse
import ctypes as ct
import hashlib
from pathlib import Path

from trial import Buffer, Session, digest

BUILDS = (Path("build/bench-odd.so"), Path("build/bench-odd-alt.so"))
SUITES = ("hot", "mixed", "tiny", "size", "stream")


def run(session, path, lib, suite, seed, t, n):
    offset = 2 if suite == "size" else 0
    a, b, c, expected, dst = (Buffer(n * 2, offset) for _ in range(5))
    inputs = lib.inputs
    inputs.argtypes = [ct.c_void_p] * 4 + [ct.c_size_t, ct.c_uint, ct.c_int, ct.c_int]
    inputs.restype = None
    mode = {"mixed": 1, "tiny": 2}.get(suite, 0)
    inputs(a.ptr, b.ptr, c.ptr, expected.ptr, n, seed, t == "bfloat", mode)
    timer = lib.measure
    timer.argtypes = [ct.c_void_p] * 5 + [ct.c_size_t] * 2
    timer.restype = ct.c_uint64

    def identity():
        h = hashlib.sha256(a.view)
        h.update(b.view)
        h.update(c.view)
        return h.hexdigest()

    def measure(name, reps):
        fn = getattr(lib, f"{name}_{t}_fma")
        return timer(fn, a.ptr, b.ptr, c.ptr, dst.ptr, n, reps)

    source = identity()
    bases = ["pair", "screen"]
    if mode == 0 or t == "half":
        bases.append("stock")
    if mode == 0:
        bases.append("single")
    if t == "bfloat":
        bases.append("integer")
    label = f"{suite}-{t}-{n}"
    if session is None:
        for name in [*bases, "opt"]:
            dst.clear(0x55)
            measure(name, 1)
            if dst.view != expected.view:
                raise ValueError(f"mismatch: {path.stem} {label} {name} {seed}")
    else:
        for base in bases:
            session.pair(
                path.stem,
                seed,
                label,
                source,
                expected.view,
                dst,
                base,
                "opt",
                measure,
                units=n,
            )
    if identity() != source:
        raise ValueError("mutated input")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--suite", choices=SUITES)
    group.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    args = p.parse_args()
    session = None
    if args.suite:
        if args.cpu is None or args.out is None:
            p.error("use --out and --cpu")
        session = Session(args.out, args.cpu, BUILDS, False)
        session.metadata["artifacts"] = {
            file: digest((Path("build") / file).read_bytes())
            for file in [
                "AsIf.so",
                "odd-input.ll",
                "odd-stock.ll",
                "odd-opt.ll",
                "odd-stock.o",
                "odd-opt.o",
                "odd-controls.o",
            ]
        }
    for suite in SUITES if args.check else [args.suite]:
        lengths = {"size": (3, 17, 257, 65539), "stream": (16777216,)}.get(
            suite, (4096,)
        )
        for path in BUILDS:
            lib = ct.CDLL(str(path.resolve()))
            for seed in (11, 29, 47):
                for t in ("half", "bfloat"):
                    for n in lengths:
                        run(session, path, lib, suite, seed, t, n)
        if args.check:
            print(f"odd: {suite} passed on both layouts")
    if session:
        session.finish()


if __name__ == "__main__":
    main()
