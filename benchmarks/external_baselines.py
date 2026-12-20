"""External real-world baseline control: PyTorch 2.16.0+cpu vs as-if AVX-512.

Measures single-threaded CPU throughput and exact IEEE-754 rounding contracts
(Pythagorean ties, overflow/underflow, hypot(+-Inf, NaN), and random/near-circle
error counts) for:
  1. torch.hypot (float32 & float64) vs as-if AVX-512 CR hypotf/hypot & CORE-MATH
  2. torch.hypot(x, y) < 1.0 vs as-if AVX-512 verified hypotf/hypot < r
  3. torch.cdist(P, P) < r (dense pairwise radius query, N=2048 2D & 3D) vs
     as-if AVX-512 spatial radius-query neighbor graph (same exact point cloud!)

Run via Nix dev shell with the repo's local PyTorch wheel:
  STDLIB=$(ldd build/AsIf.so | awk '$1=="libstdc++.so.6"{sub(/\\/libstdc.*$/,"",$3); print $3}')
  OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \\
    LD_LIBRARY_PATH="$STDLIB" PYTHONPATH=.local/torch-2.16.0+cpu:benchmarks \\
    taskset -c 11 .local/detector-venv/bin/python -B benchmarks/external_baselines.py
"""

import ctypes as ct
import json
import math
import struct
import time
from pathlib import Path

import torch  # ty: ignore[import-not-found]
from hypot import bind as bind_hypot
from trial import Buffer


def u32_to_f32(u):
    return struct.unpack("<f", struct.pack("<I", u))[0]


def f32_to_u32(f):
    return struct.unpack("<I", struct.pack("<f", f))[0]


def u64_to_f64(u):
    return struct.unpack("<d", struct.pack("<Q", u))[0]


def f64_to_u64(d):
    return struct.unpack("<Q", struct.pack("<d", d))[0]


def time_fn(fn, warmup=10, reps=200):
    for _ in range(warmup):
        fn()
    t0 = time.perf_counter_ns()
    for _ in range(reps):
        fn()
    return (time.perf_counter_ns() - t0) / reps


def main():
    torch.set_num_threads(1)
    lib = ct.CDLL(str(Path("build/bench-hypot.so").resolve()))
    bind_hypot(lib)

    report = {
        "torch_version": torch.__version__,
        "torch_num_threads": torch.get_num_threads(),
        "accuracy_contracts": {},
        "timings": {},
    }

    # 1. Exact IEEE-754 edge-case contract audit for torch.hypot
    # Pythagorean ties from AsIf/Float/Hypot.lean
    tie_f32_even = (u32_to_f32(0x3F19999F), u32_to_f32(0x3F4CCCD4), 0x3F800004)
    tie_f32_odd = (u32_to_f32(0x3F1999A5), u32_to_f32(0x3F4CCCDC), 0x3F80000A)
    tie_f64_odd = (
        u64_to_f64(0x3FE3333333333335),
        u64_to_f64(0x3FE999999999999C),
        0x3FF0000000000002,
    )
    tie_f64_even = (
        u64_to_f64(0x3FE333333333333B),
        u64_to_f64(0x3FE99999999999A4),
        0x3FF0000000000006,
    )

    t_even32 = f32_to_u32(
        torch.hypot(
            torch.tensor([tie_f32_even[0]], dtype=torch.float32),
            torch.tensor([tie_f32_even[1]], dtype=torch.float32),
        ).item()
    )
    t_odd32 = f32_to_u32(
        torch.hypot(
            torch.tensor([tie_f32_odd[0]], dtype=torch.float32),
            torch.tensor([tie_f32_odd[1]], dtype=torch.float32),
        ).item()
    )
    t_odd64 = f64_to_u64(
        torch.hypot(
            torch.tensor([tie_f64_odd[0]], dtype=torch.float64),
            torch.tensor([tie_f64_odd[1]], dtype=torch.float64),
        ).item()
    )
    t_even64 = f64_to_u64(
        torch.hypot(
            torch.tensor([tie_f64_even[0]], dtype=torch.float64),
            torch.tensor([tie_f64_even[1]], dtype=torch.float64),
        ).item()
    )
    t_inf_nan32 = torch.hypot(
        torch.tensor([float("inf")], dtype=torch.float32),
        torch.tensor([float("nan")], dtype=torch.float32),
    ).item()
    t_fltmax32 = torch.hypot(
        torch.tensor([3.40282347e38], dtype=torch.float32),
        torch.tensor([1e30], dtype=torch.float32),
    ).item()

    # Random + near-circle rounding error audit vs exact RN-even oracle (N=4096)
    n = 4096
    x32, y32, o32 = Buffer(n * 4), Buffer(n * 4), Buffer(n * 4)
    lib.hypot_inputs32(x32.ptr, y32.ptr, n, 11, 0, 1.0)
    lib.oracle_f32_cr(x32.ptr, y32.ptr, o32.ptr, n)
    tx32 = torch.frombuffer(bytearray(x32.view), dtype=torch.float32)
    ty32 = torch.frombuffer(bytearray(y32.view), dtype=torch.float32)
    th32 = torch.hypot(tx32, ty32)
    to32 = torch.frombuffer(bytearray(o32.view), dtype=torch.float32)
    err_torch_f32 = int((th32.view(torch.int32) != to32.view(torch.int32)).sum().item())

    x64, y64, o64 = Buffer(n * 8), Buffer(n * 8), Buffer(n * 8)
    lib.hypot_inputs64(x64.ptr, y64.ptr, n, 11, 0, 1.0)
    lib.oracle_f64_cr(x64.ptr, y64.ptr, o64.ptr, n)
    tx64 = torch.frombuffer(bytearray(x64.view), dtype=torch.float64)
    ty64 = torch.frombuffer(bytearray(y64.view), dtype=torch.float64)
    th64 = torch.hypot(tx64, ty64)
    to64 = torch.frombuffer(bytearray(o64.view), dtype=torch.float64)
    err_torch_f64 = int((th64.view(torch.int64) != to64.view(torch.int64)).sum().item())

    report["accuracy_contracts"] = {
        "torch_hypot_f32_tie_even_exact": t_even32 == tie_f32_even[2],
        "torch_hypot_f32_tie_odd_exact": t_odd32 == tie_f32_odd[2],
        "torch_hypot_f64_tie_odd_exact": t_odd64 == tie_f64_odd[2],
        "torch_hypot_f64_tie_even_exact": t_even64 == tie_f64_even[2],
        "torch_hypot_f32_inf_nan_is_posinf": math.isinf(t_inf_nan32)
        and t_inf_nan32 > 0,
        "torch_hypot_f32_fltmax_no_overflow": math.isfinite(t_fltmax32),
        "torch_hypot_f32_rounding_errors_of_4096": err_torch_f32,
        "torch_hypot_f64_rounding_errors_of_4096": err_torch_f64,
    }

    # 2. Vectorized throughput: N=65536 (L2-resident, amortizes Python/ATen dispatch)
    N = 65536
    x32b, y32b, v32b = Buffer(N * 4), Buffer(N * 4), Buffer(N * 4)
    b32b, sc = Buffer((N // 16) * 2), Buffer((N // 16) * 8)
    lib.hypot_inputs32(x32b.ptr, y32b.ptr, N, 11, 0, 1.0)
    tx32b = torch.frombuffer(bytearray(x32b.view), dtype=torch.float32)
    ty32b = torch.frombuffer(bytearray(y32b.view), dtype=torch.float32)
    out32t = torch.empty_like(tx32b)
    out32b = torch.empty(N, dtype=torch.bool)

    t_torch_hypotf = (
        time_fn(lambda: torch.hypot(tx32b, ty32b, out=out32t), warmup=20, reps=300) / N
    )
    t_torch_hypotf_lt = (
        time_fn(
            lambda: torch.lt(torch.hypot(tx32b, ty32b, out=out32t), 1.0, out=out32b),
            warmup=20,
            reps=300,
        )
        / N
    )
    lib.measure_f32_cr(1, x32b.ptr, y32b.ptr, v32b.ptr, N, 20)
    t_asif_hypotf_cr = lib.measure_f32_cr(1, x32b.ptr, y32b.ptr, v32b.ptr, N, 300) / (
        300.0 * N
    )
    lib.measure_f32_bits(1, x32b.ptr, y32b.ptr, b32b.ptr, N, 1.0, sc.ptr, 20)
    t_asif_hypotf_lt = lib.measure_f32_bits(
        1, x32b.ptr, y32b.ptr, b32b.ptr, N, 1.0, sc.ptr, 300
    ) / (300.0 * N)

    x64b, y64b, v64b = Buffer(N * 8), Buffer(N * 8), Buffer(N * 8)
    b64b, sc64 = Buffer(N // 8), Buffer((N // 8) * 8)
    lib.hypot_inputs64(x64b.ptr, y64b.ptr, N, 11, 0, 1.0)
    tx64b = torch.frombuffer(bytearray(x64b.view), dtype=torch.float64)
    ty64b = torch.frombuffer(bytearray(y64b.view), dtype=torch.float64)
    out64t = torch.empty_like(tx64b)
    out64b = torch.empty(N, dtype=torch.bool)

    t_torch_hypot = (
        time_fn(lambda: torch.hypot(tx64b, ty64b, out=out64t), warmup=20, reps=200) / N
    )
    t_torch_hypot_lt = (
        time_fn(
            lambda: torch.lt(torch.hypot(tx64b, ty64b, out=out64t), 1.0, out=out64b),
            warmup=20,
            reps=200,
        )
        / N
    )
    lib.measure_f64_cr(1, x64b.ptr, y64b.ptr, v64b.ptr, N, 20)
    t_asif_hypot_cr = lib.measure_f64_cr(1, x64b.ptr, y64b.ptr, v64b.ptr, N, 200) / (
        200.0 * N
    )
    lib.measure_f64_bits(1, x64b.ptr, y64b.ptr, b64b.ptr, N, 1.0, sc64.ptr, 20)
    t_asif_hypot_lt = lib.measure_f64_bits(
        1, x64b.ptr, y64b.ptr, b64b.ptr, N, 1.0, sc64.ptr, 200
    ) / (200.0 * N)

    # 3. Real-world pairwise radius query (N=4096 in 2D): torch.cdist + radius mask vs as-if AVX-512 spatial
    M = 4096
    px, py = Buffer(M * 4), Buffer(M * 4)
    lib.spatial_inputs_2d32(px.ptr, py.ptr, M, 11)
    P = torch.stack(
        [
            torch.frombuffer(bytearray(px.view), dtype=torch.float32),
            torch.frombuffer(bytearray(py.view), dtype=torch.float32),
        ],
        dim=1,
    ).contiguous()
    t_cdist_ms = (
        time_fn(
            lambda: torch.nonzero(torch.cdist(P, P, p=2.0) < 0.05), warmup=3, reps=15
        )
        / 1e6
    )
    edges_cdist = int((torch.cdist(P, P, p=2.0) < 0.05).sum().item())

    ch, cc = Buffer(401 * 4), Buffer(401 * 4)
    sx, sy, sidx = Buffer(M * 4), Buffer(M * 4), Buffer(M * 4)
    offs, nbrs = Buffer((M + 1) * 4), Buffer(2 * 1024 * 1024 * 4)
    oe = ct.c_size_t(0)
    lib.measure_spatial_f32(
        2,
        px.ptr,
        py.ptr,
        M,
        ch.ptr,
        cc.ptr,
        sx.ptr,
        sy.ptr,
        sidx.ptr,
        offs.ptr,
        nbrs.ptr,
        2 * 1024 * 1024,
        ct.byref(oe),
        5,
    )
    t_asif_sp_ms = lib.measure_spatial_f32(
        2,
        px.ptr,
        py.ptr,
        M,
        ch.ptr,
        cc.ptr,
        sx.ptr,
        sy.ptr,
        sidx.ptr,
        offs.ptr,
        nbrs.ptr,
        2 * 1024 * 1024,
        ct.byref(oe),
        20,
    ) / (20.0 * 1e6)

    report["timings"] = {
        "n_vec": N,
        "torch_hypot_f32_ns": round(t_torch_hypotf, 4),
        "asif_cr_hypotf_ns": round(t_asif_hypotf_cr, 4),
        "speedup_cr_hypotf_vs_torch": round(t_torch_hypotf / t_asif_hypotf_cr, 2),
        "torch_hypotf_lt_ns": round(t_torch_hypotf_lt, 4),
        "asif_hypotf_lt_ns": round(t_asif_hypotf_lt, 4),
        "speedup_hypotf_lt_vs_torch": round(t_torch_hypotf_lt / t_asif_hypotf_lt, 2),
        "torch_hypot_f64_ns": round(t_torch_hypot, 4),
        "asif_cr_hypot_ns": round(t_asif_hypot_cr, 4),
        "speedup_cr_hypot_vs_torch": round(t_torch_hypot / t_asif_hypot_cr, 2),
        "torch_hypot_lt_ns": round(t_torch_hypot_lt, 4),
        "asif_hypot_lt_ns": round(t_asif_hypot_lt, 4),
        "speedup_hypot_lt_vs_torch": round(t_torch_hypot_lt / t_asif_hypot_lt, 2),
        "spatial_2d_n": M,
        "torch_cdist_radius_ms": round(t_cdist_ms, 3),
        "torch_cdist_edges": edges_cdist,
        "asif_spatial_2d_avx512_ms": round(t_asif_sp_ms, 3),
        "asif_spatial_2d_edges": int(oe.value),
        "speedup_spatial_vs_torch_cdist": round(t_cdist_ms / t_asif_sp_ms, 1),
    }

    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
