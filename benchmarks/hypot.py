"""Measure verified AVX-512 hypot kernels, LLVM as-if-hypot pass, CR hypot,
and end-to-end 2D spatial radius-query neighbor graphs. See hypot-plan.md."""

import argparse
import ctypes as ct
import hashlib
import json
from pathlib import Path

from trial import Buffer, Session, digest

BUILDS = (Path("build/bench-hypot.so"), Path("build/bench-hypot-alt.so"))
SUITES = ("kernels", "llvm", "cr", "spatial")
SEEDS = (11, 29, 47)


def bind(lib):
    lib.hypot_inputs32.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint32, ct.c_int, ct.c_float]
    lib.hypot_inputs64.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint32, ct.c_int, ct.c_double]
    lib.hypot_inputs3d32.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint32, ct.c_float]
    lib.spatial_inputs_2d32.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint32]
    lib.spatial_inputs_2d64.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint32]

    lib.measure_f32_bits.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_float, ct.c_void_p, ct.c_size_t]
    lib.measure_f32_bits.restype = ct.c_uint64
    lib.measure_f64_bits.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_double, ct.c_void_p, ct.c_size_t]
    lib.measure_f64_bits.restype = ct.c_uint64
    lib.measure_f32_llvm.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_size_t]
    lib.measure_f32_llvm.restype = ct.c_uint64
    lib.measure_f64_llvm.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_size_t]
    lib.measure_f64_llvm.restype = ct.c_uint64
    lib.measure_f32_cr.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_size_t]
    lib.measure_f32_cr.restype = ct.c_uint64
    lib.measure_f64_cr.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_size_t]
    lib.measure_f64_cr.restype = ct.c_uint64
    lib.measure_f32_3d_bits.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_float, ct.c_size_t]
    lib.measure_f32_3d_bits.restype = ct.c_uint64

    lib.measure_spatial_f32.argtypes = [ct.c_int] + [ct.c_void_p] * 2 + [ct.c_size_t] + [ct.c_void_p] * 7 + [ct.c_size_t, ct.c_void_p, ct.c_size_t]
    lib.measure_spatial_f32.restype = ct.c_uint64
    lib.measure_spatial_f64.argtypes = [ct.c_int] + [ct.c_void_p] * 2 + [ct.c_size_t] + [ct.c_void_p] * 7 + [ct.c_size_t, ct.c_void_p, ct.c_size_t]
    lib.measure_spatial_f64.restype = ct.c_uint64

    lib.oracle_f32_bits.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_float]
    lib.oracle_f64_bits.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_double]
    lib.oracle_f32_cr.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t]
    lib.oracle_f64_cr.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t]
    lib.oracle_f32_3d_bits.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_float]
    lib.count_libmvec_f32_errors.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t]
    lib.count_libmvec_f32_errors.restype = ct.c_size_t
    lib.count_libmvec_f64_errors.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t]
    lib.count_libmvec_f64_errors.restype = ct.c_size_t


def run_kernels(session, lib, label, seed):
    # 1. FP32 AVX-512 verified 2-FMA row vs scalar glibc hypotf
    for name, n, near in (
        ("f32-4096-unif", 4096, 0),
        ("f32-4096-near", 4096, 1),
        ("f32-65536-unif", 65536, 0),
        ("f32-4194304-stream", 4194304, 0),
    ):
        x, y = Buffer(n * 4), Buffer(n * 4)
        out_bytes = ((n + 15) // 16) * 2
        dst, exp = Buffer(out_bytes), Buffer(out_bytes)
        scratch = Buffer(((n + 15) // 16) * 8)
        lib.hypot_inputs32(x.ptr, y.ptr, n, seed, near, 1.0)
        src = hashlib.sha256(x.view).hexdigest()[:32] + hashlib.sha256(y.view).hexdigest()[:32]
        lib.oracle_f32_bits(x.ptr, y.ptr, exp.ptr, n, 1.0)
        def meas(arm, reps):
            kind = 0 if arm == "stock" else 1
            return lib.measure_f32_bits(kind, x.ptr, y.ptr, dst.ptr, n, 1.0, scratch.ptr, reps)
        if session is None:
            for arm in ("stock", "asif"):
                dst.clear(0x55)
                meas(arm, 1)
                if dst.view != exp.view:
                    raise ValueError(f"mismatch {label} {name} {arm} seed={seed}")
        else:
            session.pair(label, seed, name, src, exp.view, dst, "stock", "asif", meas, units=n)

    # 2. FP64 AVX-512 verified 2-FMA row vs scalar glibc hypot (uniform + streaming)
    for name, n, near in (
        ("f64-4096-unif", 4096, 0),
        ("f64-65536-unif", 65536, 0),
        ("f64-2097152-stream", 2097152, 0),
    ):
        x, y = Buffer(n * 8), Buffer(n * 8)
        out_bytes = (n + 7) // 8
        dst, exp = Buffer(out_bytes), Buffer(out_bytes)
        scratch = Buffer(((n + 7) // 8) * 8)
        lib.hypot_inputs64(x.ptr, y.ptr, n, seed, near, 1.0)
        src = hashlib.sha256(x.view).hexdigest()[:32] + hashlib.sha256(y.view).hexdigest()[:32]
        lib.oracle_f64_bits(x.ptr, y.ptr, exp.ptr, n, 1.0)
        def meas(arm, reps):
            kind = 0 if arm == "stock" else 1
            return lib.measure_f64_bits(kind, x.ptr, y.ptr, dst.ptr, n, 1.0, scratch.ptr, reps)
        if session is None:
            for arm in ("stock", "asif"):
                dst.clear(0x55)
                meas(arm, 1)
                if dst.view != exp.view:
                    raise ValueError(f"mismatch {label} {name} {arm} seed={seed}")
        else:
            session.pair(label, seed, name, src, exp.view, dst, "stock", "asif", meas, units=n)

    # 3. 3D FP32 hypot3 < r (3-FMA guarded AVX-512 vs scalar double sqrt)
    n = 4096
    x, y, z = Buffer(n * 4), Buffer(n * 4), Buffer(n * 4)
    out_bytes = ((n + 15) // 16) * 2
    dst, exp = Buffer(out_bytes), Buffer(out_bytes)
    lib.hypot_inputs3d32(x.ptr, y.ptr, z.ptr, n, seed, 1.0)
    src = hashlib.sha256(x.view).hexdigest()[:21] + hashlib.sha256(y.view).hexdigest()[:21] + hashlib.sha256(z.view).hexdigest()[:22]
    lib.oracle_f32_3d_bits(x.ptr, y.ptr, z.ptr, exp.ptr, n, 1.0)
    def meas3(arm, reps):
        return lib.measure_f32_3d_bits(0 if arm == "stock" else 1, x.ptr, y.ptr, z.ptr, dst.ptr, n, 1.0, reps)
    if session is None:
        for arm in ("stock", "asif"):
            dst.clear(0x55)
            meas3(arm, 1)
            if dst.view != exp.view:
                raise ValueError(f"mismatch {label} f32-3d-4096 {arm} seed={seed}")
    else:
        session.pair(label, seed, "f32-3d-4096", src, exp.view, dst, "stock", "asif", meas3, units=n)


def run_llvm(session, lib, label, seed):
    for name, n, near in (
        ("llvm-f32-4096-unif", 4096, 0),
        ("llvm-f32-4096-near", 4096, 1),
        ("llvm-f32-65536-unif", 65536, 0),
    ):
        x, y = Buffer(n * 4), Buffer(n * 4)
        dst, exp = Buffer(n), Buffer(n)
        lib.hypot_inputs32(x.ptr, y.ptr, n, seed, near, 1.0)
        src = hashlib.sha256(x.view).hexdigest()[:32] + hashlib.sha256(y.view).hexdigest()[:32]
        lib.measure_f32_llvm(0, x.ptr, y.ptr, exp.ptr, n, 1)
        def meas(arm, reps):
            return lib.measure_f32_llvm(0 if arm == "stock" else 1, x.ptr, y.ptr, dst.ptr, n, reps)
        if session is None:
            dst.clear(0x55)
            meas("asif_llvm", 1)
            if dst.view != exp.view:
                raise ValueError(f"mismatch {label} {name} seed={seed}")
        else:
            session.pair(label, seed, name, src, exp.view, dst, "stock", "asif_llvm", meas, units=n)

    for name, n, near in (("llvm-f64-4096-unif", 4096, 0), ("llvm-f64-65536-unif", 65536, 0)):
        x, y = Buffer(n * 8), Buffer(n * 8)
        dst, exp = Buffer(n), Buffer(n)
        lib.hypot_inputs64(x.ptr, y.ptr, n, seed, near, 1.0)
        src = hashlib.sha256(x.view).hexdigest()[:32] + hashlib.sha256(y.view).hexdigest()[:32]
        lib.measure_f64_llvm(0, x.ptr, y.ptr, exp.ptr, n, 1)
        def meas(arm, reps):
            return lib.measure_f64_llvm(0 if arm == "stock" else 1, x.ptr, y.ptr, dst.ptr, n, reps)
        if session is None:
            dst.clear(0x55)
            meas("asif_llvm", 1)
            if dst.view != exp.view:
                raise ValueError(f"mismatch {label} {name} seed={seed}")
        else:
            session.pair(label, seed, name, src, exp.view, dst, "stock", "asif_llvm", meas, units=n)


def run_cr(session, lib, label, seed):
    # Correctly-rounded AVX-512 hypotf value vs scalar glibc hypotf (100% bit-exact!).
    # Note: for FP64, glibc scalar hypot itself has ~0.5% rounding errors, so we record
    # FP64 CR vs exact oracle & timing separately in control metadata if stock differs!
    for name, n, near in (("cr-f32-4096-unif", 4096, 0), ("cr-f32-4096-near", 4096, 1)):
        x, y = Buffer(n * 4), Buffer(n * 4)
        dst, exp = Buffer(n * 4), Buffer(n * 4)
        lib.hypot_inputs32(x.ptr, y.ptr, n, seed, near, 1.0)
        src = hashlib.sha256(x.view).hexdigest()[:32] + hashlib.sha256(y.view).hexdigest()[:32]
        lib.oracle_f32_cr(x.ptr, y.ptr, exp.ptr, n)
        def meas(arm, reps):
            return lib.measure_f32_cr(0 if arm == "stock" else 1, x.ptr, y.ptr, dst.ptr, n, reps)
        if session is None:
            for arm in ("stock", "asif_cr"):
                dst.clear(0x55)
                meas(arm, 1)
                if dst.view != exp.view:
                    raise ValueError(f"mismatch {label} {name} {arm} seed={seed}")
        else:
            session.pair(label, seed, name, src, exp.view, dst, "stock", "asif_cr", meas, units=n)


def run_spatial(session, lib, label, seed):
    # End-to-end 2D spatial radius-query neighbor-graph construction (N = 16384 points, r = 0.05).
    n = 16384
    ncells = 20 * 20
    max_edges = 8 * 1024 * 1024

    # FP32 spatial: stock vs LLVM pass (zero code change) AND stock vs AVX-512 verified kernel!
    x32, y32 = Buffer(n * 4), Buffer(n * 4)
    lib.spatial_inputs_2d32(x32.ptr, y32.ptr, n, seed)
    src32 = hashlib.sha256(x32.view).hexdigest()[:32] + hashlib.sha256(y32.view).hexdigest()[:32]
    chead = Buffer((ncells + 1) * 4)
    ccnt = Buffer((ncells + 1) * 4)
    sx32, sy32 = Buffer(n * 4), Buffer(n * 4)
    sidx = Buffer(n * 4)
    offsets = Buffer((n + 1) * 4)
    neighbors = Buffer(max_edges * 4)
    out_edges = ct.c_size_t(0)

    # Compute stock expected CSR graph hash (offsets + active neighbors[:edges]).
    lib.measure_spatial_f32(0, x32.ptr, y32.ptr, n, chead.ptr, ccnt.ptr,
                            sx32.ptr, sy32.ptr, sidx.ptr, offsets.ptr, neighbors.ptr,
                            max_edges, ct.byref(out_edges), 1)
    e32 = out_edges.value
    if e32 == 0 or e32 >= max_edges:
        raise ValueError(f"unexpected edge count {e32}")
    # Pack offsets + neighbors[:e32] into one contiguous output Buffer for exact SHA-256 checking!
    graph_bytes32 = (n + 1 + e32) * 4
    exp32 = Buffer(graph_bytes32)
    dst32 = Buffer(graph_bytes32)
    exp32.view[:(n + 1) * 4] = offsets.view
    exp32.view[(n + 1) * 4:] = neighbors.view[:e32 * 4]

    for cand_name, kind_id in (("llvm", 1), ("avx512", 2)):
        def meas_sp32(arm, reps, kid=kind_id):
            k = 0 if arm == "stock" else kid
            oe = ct.c_size_t(0)
            dt = lib.measure_spatial_f32(k, x32.ptr, y32.ptr, n, chead.ptr, ccnt.ptr,
                                         sx32.ptr, sy32.ptr, sidx.ptr, offsets.ptr, neighbors.ptr,
                                         max_edges, ct.byref(oe), reps)
            if oe.value != e32:
                raise ValueError(f"edge count mismatch: {oe.value} != {e32}")
            dst32.view[:(n + 1) * 4] = offsets.view
            dst32.view[(n + 1) * 4:] = neighbors.view[:e32 * 4]
            return dt
        if session is None:
            dst32.clear(0x55)
            meas_sp32(cand_name, 1)
            if dst32.view != exp32.view:
                raise ValueError(f"mismatch {label} spatial-f32-{cand_name} seed={seed}")
        else:
            session.pair(label, seed, f"spatial-f32-{n}-{cand_name}", src32, exp32.view, dst32,
                         "stock", cand_name, meas_sp32, units=n)

    # FP64 spatial: stock vs LLVM pass AND stock vs AVX-512 verified kernel!
    x64, y64 = Buffer(n * 8), Buffer(n * 8)
    lib.spatial_inputs_2d64(x64.ptr, y64.ptr, n, seed)
    src64 = hashlib.sha256(x64.view).hexdigest()[:32] + hashlib.sha256(y64.view).hexdigest()[:32]
    sx64, sy64 = Buffer(n * 8), Buffer(n * 8)
    lib.measure_spatial_f64(0, x64.ptr, y64.ptr, n, chead.ptr, ccnt.ptr,
                            sx64.ptr, sy64.ptr, sidx.ptr, offsets.ptr, neighbors.ptr,
                            max_edges, ct.byref(out_edges), 1)
    e64 = out_edges.value
    if e64 == 0 or e64 >= max_edges:
        raise ValueError(f"unexpected edge count {e64}")
    graph_bytes64 = (n + 1 + e64) * 4
    exp64 = Buffer(graph_bytes64)
    dst64 = Buffer(graph_bytes64)
    exp64.view[:(n + 1) * 4] = offsets.view
    exp64.view[(n + 1) * 4:] = neighbors.view[:e64 * 4]

    for cand_name, kind_id in (("llvm", 1), ("avx512", 2)):
        def meas_sp64(arm, reps, kid=kind_id):
            k = 0 if arm == "stock" else kid
            oe = ct.c_size_t(0)
            dt = lib.measure_spatial_f64(k, x64.ptr, y64.ptr, n, chead.ptr, ccnt.ptr,
                                         sx64.ptr, sy64.ptr, sidx.ptr, offsets.ptr, neighbors.ptr,
                                         max_edges, ct.byref(oe), reps)
            if oe.value != e64:
                raise ValueError(f"edge count mismatch: {oe.value} != {e64}")
            dst64.view[:(n + 1) * 4] = offsets.view
            dst64.view[(n + 1) * 4:] = neighbors.view[:e64 * 4]
            return dt
        if session is None:
            dst64.clear(0x55)
            meas_sp64(cand_name, 1)
            if dst64.view != exp64.view:
                raise ValueError(f"mismatch {label} spatial-f64-{cand_name} seed={seed}")
        else:
            session.pair(label, seed, f"spatial-f64-{n}-{cand_name}", src64, exp64.view, dst64,
                         "stock", cand_name, meas_sp64, units=n)


def measure_controls(lib):
    """Non-bit-exact control measurements (glibc libmvec accuracy + speed, glibc scalar f64 CR errors)."""
    n = 4096
    x32, y32 = Buffer(n * 4), Buffer(n * 4)
    x64, y64 = Buffer(n * 8), Buffer(n * 8)
    b32, b64 = Buffer((n // 16) * 2), Buffer(n // 8)
    v32, v64 = Buffer(n * 4), Buffer(n * 8)
    sc = Buffer(n * 8)
    lib.hypot_inputs32(x32.ptr, y32.ptr, n, 11, 0, 1.0)
    lib.hypot_inputs64(x64.ptr, y64.ptr, n, 11, 0, 1.0)
    err_mv32 = lib.count_libmvec_f32_errors(x32.ptr, y32.ptr, n)
    err_mv64 = lib.count_libmvec_f64_errors(x64.ptr, y64.ptr, n)
    # Warmup + quick reference timing of libmvec and FP64 CR (reported strictly as non-paired control)
    lib.measure_f32_bits(2, x32.ptr, y32.ptr, b32.ptr, n, 1.0, sc.ptr, 100)
    t_mv32_lt = lib.measure_f32_bits(2, x32.ptr, y32.ptr, b32.ptr, n, 1.0, sc.ptr, 5000) / (5000.0 * n)
    lib.measure_f64_bits(2, x64.ptr, y64.ptr, b64.ptr, n, 1.0, sc.ptr, 100)
    t_mv64_lt = lib.measure_f64_bits(2, x64.ptr, y64.ptr, b64.ptr, n, 1.0, sc.ptr, 5000) / (5000.0 * n)
    lib.measure_f64_cr(0, x64.ptr, y64.ptr, v64.ptr, n, 100)
    t_stock_f64_cr = lib.measure_f64_cr(0, x64.ptr, y64.ptr, v64.ptr, n, 500) / (500.0 * n)
    lib.measure_f64_cr(1, x64.ptr, y64.ptr, v64.ptr, n, 100)
    t_asif_f64_cr = lib.measure_f64_cr(1, x64.ptr, y64.ptr, v64.ptr, n, 5000) / (5000.0 * n)
    # Check glibc scalar f64 CR errors on near-circle inputs
    lib.hypot_inputs64(x64.ptr, y64.ptr, n, 11, 1, 1.0)
    g64, o64 = Buffer(n * 8), Buffer(n * 8)
    lib.measure_f64_cr(0, x64.ptr, y64.ptr, g64.ptr, n, 1)
    lib.oracle_f64_cr(x64.ptr, y64.ptr, o64.ptr, n)
    g_arr = (ct.c_uint64 * n).from_buffer(g64.view)
    o_arr = (ct.c_uint64 * n).from_buffer(o64.view)
    glibc_f64_near_errs = sum(1 for i in range(n) if g_arr[i] != o_arr[i])
    return {
        "n": n,
        "libmvec_f32_rounding_errors": int(err_mv32),
        "libmvec_f64_rounding_errors": int(err_mv64),
        "glibc_scalar_f64_near_circle_errors": int(glibc_f64_near_errs),
        "libmvec_f32_lt_ns_per_elem": round(t_mv32_lt, 5),
        "libmvec_f64_lt_ns_per_elem": round(t_mv64_lt, 5),
        "glibc_scalar_f64_val_ns_per_elem": round(t_stock_f64_cr, 5),
        "asif_avx512_f64_cr_ns_per_elem": round(t_asif_f64_cr, 5),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--suite", choices=SUITES)
    group.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    args = p.parse_args()

    runners = {
        "kernels": run_kernels,
        "llvm": run_llvm,
        "cr": run_cr,
        "spatial": run_spatial,
    }

    session = None
    if args.suite:
        if args.cpu is None or args.out is None:
            p.error("use --out and --cpu")
        session = Session(args.out, args.cpu, BUILDS, args.exploratory)
        session.metadata["artifacts"] = {
            file: digest((Path("build") / file).read_bytes())
            for file in ("AsIf.so", "hypot_lt-x86_64.o", "hypot-llvm-stock.o", "hypot-llvm-opt.o")
        }
        lib0 = ct.CDLL(str(BUILDS[0].resolve()))
        bind(lib0)
        session.metadata["non_bit_exact_controls"] = measure_controls(lib0)

    for suite in SUITES if args.check else [args.suite]:
        for path in BUILDS:
            lib = ct.CDLL(str(path.resolve()))
            bind(lib)
            for seed in SEEDS:
                runners[suite](session, lib, path.stem, seed)
        if args.check:
            print(f"hypot bench --check: {suite} passed on both link layouts across 3 seeds")

    if args.check:
        lib0 = ct.CDLL(str(BUILDS[0].resolve()))
        bind(lib0)
        print("non-bit-exact controls:", json.dumps(measure_controls(lib0), indent=2))
    if session:
        session.finish()


if __name__ == "__main__":
    main()
