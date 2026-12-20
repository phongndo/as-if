"""Measure compiled square-root filters. See root-plan.md."""

import argparse
import ctypes as ct
import hashlib
from pathlib import Path

from trial import Buffer, Session, digest

BUILDS = (Path("build/bench-root.so"), Path("build/bench-root-alt.so"))
SUITES = ("dynamic", "literal", "invariant", "near", "size", "stream")


def matrix(suite):
    if suite == "dynamic":
        for pred in ("lt", "gt", "le", "ge", "ult", "ugt", "ule", "uge"):
            yield 2048, pred, "opt"
            if pred in ("lt", "gt"):
                yield 2048, pred, "rd"
    if suite == "literal":
        for pred in ("clt", "cgt"):
            yield 2048, pred, "opt"
    if suite == "invariant":
        for pred in ("rowlt", "rowgt"):
            for impl in ("opt", "hoist"):
                yield 2048, pred, impl
    if suite == "near":
        for pred in ("lt", "gt"):
            for impl in ("opt", "rd"):
                yield 2048, pred, impl
    if suite in ("size", "stream"):
        for n in [17, 257, 65539] if suite == "size" else [8388608]:
            yield n, "clt", "opt"
            yield n, "lt", "opt"
            yield n, "rowlt", "hoist"


def run(session, lib, label, suite, seed, width, n, pred, impl):
    size = n * (width // 8)
    x, y, dst, expected = Buffer(size), Buffer(size), Buffer(n), Buffer(n)
    inputs = getattr(lib, f"inputs{width}")
    inputs.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_int]
    inputs.restype = None
    inputs(x.ptr, y.ptr, n, seed, suite == "near")
    timer = getattr(lib, f"measure{width}")
    timer.argtypes = [ct.c_void_p] * 4 + [ct.c_size_t] * 2
    timer.restype = ct.c_uint64

    def identity():
        h = hashlib.sha256(x.view)
        h.update(y.view)
        return h.hexdigest()

    def fn(name):
        return getattr(lib, f"{name}_root{width}_{pred}")

    def measure(name, reps):
        return timer(fn(name), x.ptr, y.ptr, dst.ptr, n, reps)

    source = identity()
    expected.clear(0xFF)
    timer(fn("stock"), x.ptr, y.ptr, expected.ptr, n, 1)
    report = f"{suite}-f{width}-{n}-{pred}"
    if session is None:
        dst.clear(0x55)
        measure(impl, 1)
        if dst.view != expected.view:
            raise ValueError(f"mismatch: {label} {report} {impl} {seed}")
    else:
        session.pair(
            label,
            seed,
            report,
            source,
            expected.view,
            dst,
            "stock",
            impl,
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
                "root-input.ll",
                "root-stock.ll",
                "root-opt.ll",
                "root-stock.o",
                "root-opt.o",
                "root-directed.o",
                "root-hoisted.o",
            ]
        }
    for suite in SUITES if args.check else [args.suite]:
        for path in BUILDS:
            lib = ct.CDLL(str(path.resolve()))
            for width in (32, 64):
                for seed in (11, 29, 47):
                    for n, pred, impl in matrix(suite):
                        run(session, lib, path.stem, suite, seed, width, n, pred, impl)
        if args.check:
            print(f"root: {suite} passed on both layouts")
    if session:
        session.finish()


if __name__ == "__main__":
    main()
