"""Measure correctly-rounded AVX-512 cbrtf (vs CORE-MATH cr_cbrtf & glibc)
and LLVM as-if-cbrt comparison elimination. See cbrt-plan.md."""

import argparse
import ctypes as ct
import hashlib
import json
from pathlib import Path

from trial import Buffer, Session, digest

BUILDS = (Path("build/bench-cbrt.so"), Path("build/bench-cbrt-alt.so"))
SEEDS = (11, 29, 47)


def bind(lib):
    lib.cbrt_inputs32.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint32]
    lib.cbrt_inputs64.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint32]
    lib.measure_cbrtf_cr.argtypes = [
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    ]
    lib.measure_cbrtf_cr.restype = ct.c_uint64
    lib.measure_cbrtf_llvm.argtypes = [
        ct.c_int,
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    ]
    lib.measure_cbrtf_llvm.restype = ct.c_uint64
    lib.measure_cbrt_f64_llvm.argtypes = [
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    ]
    lib.measure_cbrt_f64_llvm.restype = ct.c_uint64
    lib.cbrt_have_coremath.argtypes = []
    lib.cbrt_have_coremath.restype = ct.c_int
    lib.count_libmvec_cbrtf_errors.argtypes = [ct.c_void_p, ct.c_size_t]
    lib.count_libmvec_cbrtf_errors.restype = ct.c_size_t
    lib.count_glibc_cbrt_f64_errors.argtypes = [ct.c_void_p, ct.c_size_t]
    lib.count_glibc_cbrt_f64_errors.restype = ct.c_size_t


def run_all(session, lib, label, seed):
    # 1. Correctly-rounded AVX-512 cbrtf vs CORE-MATH cr_cbrtf & glibc scalar
    for name, n in (
        ("cr-cbrtf-4096", 4096),
        ("cr-cbrtf-65536", 65536),
        ("cr-cbrtf-4194304-stream", 4194304),
    ):
        x = Buffer(n * 4)
        dst, exp = Buffer(n * 4), Buffer(n * 4)
        lib.cbrt_inputs32(x.ptr, n, seed)
        src = hashlib.sha256(x.view).hexdigest()
        lib.measure_cbrtf_cr(3, x.ptr, exp.ptr, n, 1)

        if lib.cbrt_have_coremath():

            def meas_cm(arm, reps, x=x, dst=dst, n=n):
                return lib.measure_cbrtf_cr(
                    3 if arm == "coremath" else 1, x.ptr, dst.ptr, n, reps
                )

            if session is None:
                for arm in ("coremath", "asif_cr"):
                    dst.clear(0x55)
                    meas_cm(arm, 1)
                    if dst.view != exp.view:
                        raise ValueError(
                            f"mismatch {label} coremath-{name} {arm} seed={seed}"
                        )
            else:
                session.pair(
                    label,
                    seed,
                    f"coremath-{name}",
                    src,
                    exp.view,
                    dst,
                    "coremath",
                    "asif_cr",
                    meas_cm,
                    units=n,
                )

        if n == 4096:

            def meas_gl(arm, reps, x=x, dst=dst, n=n):
                return lib.measure_cbrtf_cr(
                    0 if arm == "glibc" else 1, x.ptr, dst.ptr, n, reps
                )

            if session is None:
                for arm in ("glibc", "asif_cr"):
                    dst.clear(0x55)
                    meas_gl(arm, 1)
                    if dst.view != exp.view:
                        raise ValueError(
                            f"mismatch {label} glibc-{name} {arm} seed={seed}"
                        )
            else:
                session.pair(
                    label,
                    seed,
                    f"glibc-{name}",
                    src,
                    exp.view,
                    dst,
                    "glibc",
                    "asif_cr",
                    meas_gl,
                    units=n,
                )

    # 2. LLVM as-if-cbrt comparison elimination (zero code change!)
    for name, which, n in (
        ("llvm-cbrtf-lt2-4096", 0, 4096),
        ("llvm-cbrtf-lt2-65536", 0, 65536),
        ("llvm-cbrtf-ltneg-4096", 1, 4096),
    ):
        x = Buffer(n * 4)
        dst, exp = Buffer(n), Buffer(n)
        lib.cbrt_inputs32(x.ptr, n, seed)
        src = hashlib.sha256(x.view).hexdigest()
        lib.measure_cbrtf_llvm(0, which, x.ptr, exp.ptr, n, 1)

        def meas_lv(arm, reps, w=which, x=x, dst=dst, n=n):
            return lib.measure_cbrtf_llvm(
                0 if arm == "stock" else 1, w, x.ptr, dst.ptr, n, reps
            )

        if session is None:
            dst.clear(0x55)
            meas_lv("asif_llvm", 1)
            if dst.view != exp.view:
                raise ValueError(f"mismatch {label} {name} seed={seed}")
        else:
            session.pair(
                label,
                seed,
                name,
                src,
                exp.view,
                dst,
                "stock",
                "asif_llvm",
                meas_lv,
                units=n,
            )

    # 3. FP64 LLVM as-if-cbrt: cbrt(x) < 3.0 (random uniform floats away from 27.0's 4-ULP glibc bug)
    for name, n in (
        ("llvm-cbrt-f64-lt3-4096", 4096),
        ("llvm-cbrt-f64-lt3-65536", 65536),
    ):
        x64 = Buffer(n * 8)
        dst, exp = Buffer(n), Buffer(n)
        lib.cbrt_inputs64(x64.ptr, n, seed)
        src = hashlib.sha256(x64.view).hexdigest()
        lib.measure_cbrt_f64_llvm(0, x64.ptr, exp.ptr, n, 1)

        def meas_lv64(arm, reps, x64=x64, dst=dst, n=n):
            return lib.measure_cbrt_f64_llvm(
                0 if arm == "stock" else 1, x64.ptr, dst.ptr, n, reps
            )

        if session is None:
            dst.clear(0x55)
            meas_lv64("asif_llvm", 1)
            if dst.view != exp.view:
                raise ValueError(f"mismatch {label} {name} seed={seed}")
        else:
            session.pair(
                label,
                seed,
                name,
                src,
                exp.view,
                dst,
                "stock",
                "asif_llvm",
                meas_lv64,
                units=n,
            )


def measure_controls(lib):
    n = 4096
    x32 = Buffer(n * 4)
    v32 = Buffer(n * 4)
    x64 = Buffer(n * 8)
    lib.cbrt_inputs32(x32.ptr, n, 11)
    lib.cbrt_inputs64(x64.ptr, n, 11)
    err_mv32 = lib.count_libmvec_cbrtf_errors(x32.ptr, n)
    err_gl64 = lib.count_glibc_cbrt_f64_errors(x64.ptr, n)
    lib.measure_cbrtf_cr(2, x32.ptr, v32.ptr, n, 100)
    t_mv32 = lib.measure_cbrtf_cr(2, x32.ptr, v32.ptr, n, 5000) / (5000.0 * n)
    return {
        "n": n,
        "have_coremath": bool(lib.cbrt_have_coremath()),
        "libmvec_cbrtf_rounding_errors": int(err_mv32),
        "libmvec_cbrtf_ns_per_elem": round(t_mv32, 5),
        "glibc_scalar_cbrt_f64_rounding_errors": int(err_gl64),
    }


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
            for file in ("AsIf.so", "cbrt-llvm-stock.o", "cbrt-llvm-opt.o")
        }
        lib0 = ct.CDLL(str(BUILDS[0].resolve()))
        bind(lib0)
        session.metadata["non_bit_exact_controls"] = measure_controls(lib0)

    for path in BUILDS:
        lib = ct.CDLL(str(path.resolve()))
        bind(lib)
        for seed in SEEDS:
            run_all(session, lib, path.stem, seed)
    if args.check:
        lib0 = ct.CDLL(str(BUILDS[0].resolve()))
        bind(lib0)
        print("cbrt bench --check: passed on both link layouts across 3 seeds")
        print("non-bit-exact controls:", json.dumps(measure_controls(lib0), indent=2))
    if session:
        session.finish()


if __name__ == "__main__":
    main()
