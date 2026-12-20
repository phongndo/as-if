"""Measure LLVM 23 as-if-explog pass against stock Clang 23 and AVX-512 libmvec.
See explog-plan.md."""

import argparse
import ctypes as ct
import hashlib
from pathlib import Path

from trial import Buffer, Session, digest

BUILDS = (Path("build/bench-explog.so"), Path("build/bench-explog-alt.so"))
SEEDS = (11, 29, 47)


def bind(lib):
    lib.explog_inputs32.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint32, ct.c_int]
    lib.explog_inputs64.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint32, ct.c_int]
    lib.measure_explog_f32.argtypes = [
        ct.c_int,
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    ]
    lib.measure_explog_f32.restype = ct.c_uint64
    lib.measure_explog_f64.argtypes = [
        ct.c_int,
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    ]
    lib.measure_explog_f64.restype = ct.c_uint64


def run_all(session, lib, label, seed):
    specs = [
        ("expf-gt05-4096", False, 0, 4096, "stock", 0),
        ("expf-gt05-4096-mvec", False, 0, 4096, "libmvec", 2),
        ("logf-gtneg1-4096", False, 1, 4096, "stock", 0),
        ("logf-gtneg1-4096-mvec", False, 1, 4096, "libmvec", 2),
        ("expf-gt05-65536", False, 0, 65536, "stock", 0),
        ("exp-f64-gt05-4096", True, 0, 4096, "stock", 0),
        ("exp-f64-gt05-4096-mvec", True, 0, 4096, "libmvec", 2),
        ("log-f64-gtneg1-4096", True, 1, 4096, "stock", 0),
        ("log-f64-gtneg1-4096-mvec", True, 1, 4096, "libmvec", 2),
        ("exp-f64-gt05-65536", True, 0, 65536, "stock", 0),
    ]
    for name, is_f64, which, n, base_name, base_id in specs:
        x = Buffer(n * (8 if is_f64 else 4))
        dst, exp = Buffer(n), Buffer(n)
        if is_f64:
            lib.explog_inputs64(x.ptr, n, seed, which)
            fn = lib.measure_explog_f64
        else:
            lib.explog_inputs32(x.ptr, n, seed, which)
            fn = lib.measure_explog_f32
        src = hashlib.sha256(x.view).hexdigest()
        fn(0, which, x.ptr, exp.ptr, n, 1)

        def meas(
            arm, reps, f=fn, w=which, bid=base_id, bn=base_name, x=x, dst=dst, n=n
        ):
            return f(bid if arm == bn else 1, w, x.ptr, dst.ptr, n, reps)

        if session is None:
            for arm in (base_name, "asif_llvm"):
                dst.clear(0x55)
                meas(arm, 1)
                if dst.view != exp.view:
                    raise ValueError(f"mismatch {label} {name} {arm} seed={seed}")
        else:
            session.pair(
                label,
                seed,
                name,
                src,
                exp.view,
                dst,
                base_name,
                "asif_llvm",
                meas,
                units=n,
            )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--run", action="store_true")
    group.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    args = p.parse_args()

    session = None
    if args.run:
        if args.cpu is None or args.out is None:
            p.error("use --out and --cpu")
        session = Session(args.out, args.cpu, BUILDS, args.exploratory)
        session.metadata["artifacts"] = {
            file: digest((Path("build") / file).read_bytes())
            for file in ("AsIf.so", "explog-llvm-stock.o", "explog-llvm-opt.o")
        }

    for path in BUILDS:
        lib = ct.CDLL(str(path.resolve()))
        bind(lib)
        for seed in SEEDS:
            run_all(session, lib, path.stem, seed)
    if args.check:
        print(
            "explog bench --check: passed bit-for-bit on both link layouts across 3 seeds (10 workloads)"
        )
    if session:
        session.finish()


if __name__ == "__main__":
    main()
