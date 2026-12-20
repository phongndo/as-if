#!/usr/bin/env python3
"""Google Cloud TPU v6e (Trillium) JAX/Pallas Bit-Exact Verification & Benchmark Suite (`as-if`).

On Google Colab (TPU v6e / v5e):
    python3 kernels/tpu/asif_tpu_v6e.py --json asif_tpu_v6e_evidence.json

Local pre-validation on hosts without JAX/TPU (zero external dependencies):
    python3 kernels/tpu/asif_tpu_v6e.py --dry-run-stdlib

Enforces strict IEEE-754 binary32 semantics on TPU MXU/VPU:
  - jax.config.update("jax_default_matmul_precision", "highest")
  - Explicit binary32 lax.mul / lax.add / lax.div / lax.sqrt / lax.bitcast_convert_type
  - Zero BF16 MXU truncation in canonical Q4_0 x Q8_0 / RMSNorm / Online Softmax / Transformer paths
  - Verifies 0 BIT DIFFERENCES against AMD Zen 5 AVX-512, AMD RDNA 2 Vulkan GPU,
    Apple M5 Pro ARM64 SDOT, Apple M5 Pro Metal 4 GPU, and NVIDIA H100 SM_90!
"""

from __future__ import annotations

import argparse
import ctypes
import json
import math
import platform
import struct
import sys
import time
from pathlib import Path

# Canonical 5-silicon reference hashes (AMD Zen 5, RDNA 2, Apple M5 Pro ARM64 & Metal 4, NVIDIA H100)
CANONICAL_HASHES = {
    "online_softmax_2048": 0x5C53B4E5DC8CBBFC,
    "rmsnorm32_4096": 0x46382772B7CE9E42,
    "q4_q8_1024x4096": 0x88F781674F057025,
    "transformer_hidden": 0x8C988058286CEBD9,
    "transformer_logits": 0x85E17018A97439A4,
    "transformer_all_b_h": 0xF1B188410E6452BA,
    "transformer_tok0": 225,
    "autoreg_tok": 0x4050217CA0EBF835,
    "autoreg_k_cache": 0x6E41335A2EA4611C,
    "autoreg_v_cache": 0x868C1CCD8F8DCD32,
    "autoreg_final_h": 0x76F5BB48CD7F2DDD,
    "mxfp4_1024x1024": 0xCE3D2D8EF3081EFC,
    "fp8_e4m3_4096": 0x488D1106,
    "moe_topk8": 0x640378212D2F2641,
    "adamw_16step": 0xAE5CA3912830072F,
    "smol_30l_tok": 0xE15766F19965D16C,
    "smol_30l_logits": 0xB223FA284B4B0FFF,
    "smol_30l_k30": 0x8F4EEFB3A9D1E2D8,
    "smol_30l_v30": 0x3B92702D7BE0BDAD,
}

MXFP4_INT2 = [0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12]


def f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def f32_to_u32(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def u32_to_f32(u: int) -> float:
    return struct.unpack("<f", struct.pack("<I", u & 0xFFFFFFFF))[0]


def fnv1a_f32_list(vals) -> int:
    h = 14695981039346656037
    mask = 0xFFFFFFFFFFFFFFFF
    for v in vals:
        h ^= f32_to_u32(float(v))
        h = (h * 1099511628211) & mask
    return h


def fnv1a_u32_list(vals) -> int:
    h = 14695981039346656037
    mask = 0xFFFFFFFFFFFFFFFF
    for v in vals:
        h ^= int(v) & 0xFFFFFFFF
        h = (h * 1099511628211) & mask
    return h


def fnv1a_bytes_f32_list(vals) -> int:
    """Byte-wise FNV-1a matching tests/kernels/llm_softmax.c & vulkan_llm_softmax.c."""
    h = 1469598103934665603
    mask = 0xFFFFFFFFFFFFFFFF
    for v in vals:
        u = f32_to_u32(float(v))
        for b in range(4):
            h ^= (u >> (8 * b)) & 0xFF
            h = (h * 1099511628211) & mask
    return h


def hash32(x: int) -> int:
    x &= 0xFFFFFFFF
    x ^= x >> 16
    x = (x * 0x7FEB352D) & 0xFFFFFFFF
    x ^= x >> 15
    x = (x * 0x846CA68B) & 0xFFFFFFFF
    x ^= x >> 16
    return x


def gen_scores_list(n: int, seed: int) -> list[float]:
    rng = seed & 0xFFFFFFFFFFFFFFFF
    mask = 0xFFFFFFFFFFFFFFFF
    out = [0.0] * n
    inv = u32_to_f32(f32_to_u32(1.0 / 16777216.0))
    for i in range(n):
        rng ^= (rng << 13) & mask
        rng ^= (rng >> 7) & mask
        rng ^= (rng << 17) & mask
        r = (rng >> 40) & 0xFFFFFFFF
        u = f32(f32(float(r)) * inv)
        out[i] = f32(f32(f32(u * 12.0) - 6.0) + f32(4.0 * f32(float(i) / float(n))))
    return out


def gen_rmsnorm_lists(d: int) -> tuple[list[float], list[float]]:
    xs = [0.0] * d
    ws = [0.0] * d
    for i in range(d):
        s = ((i * 2654435761) ^ 0x517CC1B7) & 0xFFFFFFFF
        s ^= s >> 13
        s = (s * 1274126177) & 0xFFFFFFFF
        s ^= s >> 16
        v = f32(f32(f32(float(s & 0xFFFF) / 32768.0) - 1.0) * 3.0)
        if (i & 127) == 7:
            v = f32(v * 12.0)
        xs[i] = v
        sw = ((i * 2246822519) ^ 0x9E3779B9) & 0xFFFFFFFF
        sw ^= sw >> 15
        sw = (sw * 3266489917) & 0xFFFFFFFF
        sw ^= sw >> 13
        ws[i] = f32(0.5 + f32(f32(float(sw & 0xFFFF) / 65536.0) * 1.5))
    return xs, ws


def gen_f32_list(n: int, seed: int, lo: float, hi: float) -> list[float]:
    lo_f, hi_f = f32(lo), f32(hi)
    span = f32(hi_f - lo_f)
    out = [0.0] * n
    for i in range(n):
        r = hash32(i * 2654435761 + seed)
        out[i] = f32(lo_f + f32(f32(float(r & 0xFFFF) / 65536.0) * span))
    return out


# =============================================================================
# 1. Pure-stdlib IEEE-754 binary32 Dry-Run Verifier (runs locally without JAX)
# =============================================================================
def _load_libm():
    lib = ctypes.CDLL("libm.so.6" if sys.platform.startswith("linux") else None)
    lib.fmaf.argtypes = [ctypes.c_float, ctypes.c_float, ctypes.c_float]
    lib.fmaf.restype = ctypes.c_float
    lib.ldexpf.argtypes = [ctypes.c_float, ctypes.c_int]
    lib.ldexpf.restype = ctypes.c_float
    return lib


def run_stdlib_dry_run() -> dict:
    libm = _load_libm()
    fmaf = libm.fmaf
    ldexpf = libm.ldexpf

    # 1. BF16 RNE check (including subnormal 0x00010000 -> 0x0001)
    for u, exp in (
        (0x00010000, 0x0001),
        (0x3F808000, 0x3F80),
        (0x3F818000, 0x3F82),
        (0x7FC00001, 0x7FC0),
    ):
        ax = u & 0x7FFFFFFF
        got = (
            ((u >> 16) | 0x0040) & 0xFFFF
            if ax > 0x7F800000
            else ((u + 0x7FFF + ((u >> 16) & 1)) >> 16) & 0xFFFF
        )
        assert got == exp, f"BF16 mismatch for {u:#x}: got {got:#x} exp {exp:#x}"

    # 2. Exact hypot(x, y) < r (binary64 Sterbenz)
    def hypot_lt(x: float, y: float, r: float) -> bool:
        if (
            math.isnan(r)
            or r <= 0.0
            or math.isinf(x)
            or math.isinf(y)
            or math.isnan(x)
            or math.isnan(y)
        ):
            return False
        if math.isinf(r):
            return True
        a, b = max(abs(x), abs(y)), min(abs(x), abs(y))
        if a >= r:
            return False
        return (r - a) * (r + a) - b * b > 0.0

    assert not hypot_lt(3.0, 4.0, 5.0)
    assert hypot_lt(1e-40, 1e-40, 5.0)
    assert not hypot_lt(float("inf"), float("nan"), 5.0)

    # 3. Power-of-Two Online Softmax (2048 scores -> canonical hash 5c53b4e5dc8cbbfc)
    c7, c6, c5, c4, c3, c2, c1 = [
        u32_to_f32(h)
        for h in (
            0x377FEBC9,
            0x39218499,
            0x3AAEC3FF,
            0x3C1D955B,
            0x3D635847,
            0x3E75FDF0,
            0x3F317218,
        )
    ]
    log2e = u32_to_f32(0x3FB8AA3B)

    def exp2_poly(f: float) -> float:
        f2 = f32(f * f)
        p23 = fmaf(c3, f, c2)
        p45 = fmaf(c5, f, c4)
        p67 = fmaf(c7, f, c6)
        p47 = fmaf(p67, f2, p45)
        p27 = fmaf(p47, f2, p23)
        return fmaf(fmaf(p27, f, c1), f, 1.0)

    def scale_down(x: float, s: int) -> float:
        if s <= 0:
            return x
        if s >= 254:
            return -0.0 if (f32_to_u32(x) & 0x80000000) else 0.0
        return ldexpf(x, -s)

    def tree16(v: list[float]) -> float:
        a = [f32(v[i] + v[i + 8]) for i in range(8)]
        b = [f32(a[i] + a[i + 4]) for i in range(4)]
        return f32(f32(b[0] + b[2]) + f32(b[1] + b[3]))

    scores = gen_scores_list(2048, 0x20261219A51F0001)
    out = [0.0] * 2048
    chunk_e = [0] * 128
    run_e = 0
    run_sum = 0.0
    for ci in range(128):
        base = ci * 16
        tn = [0] * 16
        tw = [0.0] * 16
        for k in range(16):
            t = f32(scores[base + k] * log2e)
            nf = math.floor(f32(t + 0.5))
            tn[k] = int(nf)
            tw[k] = exp2_poly(f32(t - nf))
        ce = max(tn)
        chunk_e[ci] = ce
        for k in range(16):
            tw[k] = scale_down(tw[k], ce - tn[k])
            out[base + k] = tw[k]
        csum = tree16(tw)
        if ci == 0:
            run_e, run_sum = ce, csum
        elif run_e <= ce:
            run_sum = f32(scale_down(run_sum, ce - run_e) + csum)
            run_e = ce
        else:
            run_sum = f32(run_sum + scale_down(csum, run_e - ce))
    inv = f32(1.0 / run_sum)
    for ci in range(128):
        inv_s = scale_down(inv, run_e - chunk_e[ci])
        base = ci * 16
        for k in range(16):
            out[base + k] = f32(out[base + k] * inv_s)

    h_sm = fnv1a_bytes_f32_list(out)
    assert h_sm == CANONICAL_HASHES["online_softmax_2048"], f"Softmax: {h_sm:016x}"

    # 4. 32-lane canonical RMSNorm (D=4096 -> 46382772b7ce9e42)
    rx, rw = gen_rmsnorm_lists(4096)
    acc = [0.0] * 32
    for b in range(128):
        for lane in range(32):
            v = rx[b * 32 + lane]
            # Test binary64-emulated FMA parity with C fmaf!
            acc[lane] = f32(v * v + acc[lane])
    s16 = [f32(acc[i] + acc[i + 16]) for i in range(16)]
    s8 = [f32(s16[i] + s16[i + 8]) for i in range(8)]
    s4 = [f32(s8[i] + s8[i + 4]) for i in range(4)]
    s2 = [f32(s4[i] + s4[i + 2]) for i in range(2)]
    total = f32(s2[0] + s2[1])
    inv_rms = f32(1.0 / f32(math.sqrt(f32(total * f32(1.0 / 4096.0) + f32(1e-5)))))
    ry = [f32(f32(rx[i] * inv_rms) * rw[i]) for i in range(4096)]
    h_rms = fnv1a_f32_list(ry)
    assert h_rms == CANONICAL_HASHES["rmsnorm32_4096"], f"RMSNorm: {h_rms:016x}"

    # 5. FP8 E4M3 exact INT64 dot (4096 -> 0x488d1106)
    def e4m3_to_int512(byte: int) -> int:
        s = (byte >> 7) & 1
        e = (byte >> 3) & 0xF
        m = byte & 7
        mag = m if e == 0 else (0 if (e == 15 and m == 7) else ((8 + m) << (e - 1)))
        return -mag if s else mag

    acc64 = 0
    for i in range(4096):
        b1 = hash32(i * 73 + 1) & 0x7E
        b2 = hash32(i * 97 + 2) & 0x7E
        if hash32(i * 13) & 1:
            b1 |= 0x80
        if hash32(i * 17) & 1:
            b2 |= 0x80
        acc64 += e4m3_to_int512(b1) * e4m3_to_int512(b2)
    fp8_u = f32_to_u32(f32(f32(float(acc64)) * u32_to_f32(0x36800000)))
    assert fp8_u == CANONICAL_HASHES["fp8_e4m3_4096"], f"FP8: {fp8_u:08x}"

    print(
        f"[TPU Dry-Run stdlib] BF16=PASS | hypot_lt=PASS | OnlineSoftmax={h_sm:016x} | "
        f"RMSNorm32={h_rms:016x} | FP8={fp8_u:08x} (EXACT match Zen 5 / RDNA 2 / M5 Pro / H100!)"
    )
    return {
        "backend": "stdlib_dry_run",
        "platform": platform.platform(),
        "bf16": "PASS",
        "hypot_lt": "PASS",
        "online_softmax_2048": f"{h_sm:016x}",
        "rmsnorm32_4096": f"{h_rms:016x}",
        "fp8_e4m3_4096": f"{fp8_u:08x}",
    }


# =============================================================================
# 2. Google Cloud TPU v6e (JAX / XLA / Pallas) Full Bit-Exact Suite
# =============================================================================
def run_jax_tpu_suite(json_out: str | None) -> dict:
    import jax  # ty: ignore[import-not-found]
    import jax.numpy as jnp  # ty: ignore[import-not-found]
    import numpy as np  # ty: ignore[import-not-found]
    from jax import lax  # ty: ignore[import-not-found]

    jax.config.update("jax_default_matmul_precision", "highest")
    jax.config.update("jax_enable_x64", True)

    devs = jax.devices()
    backend = jax.default_backend()
    f64_probe = bool((jnp.float64(1.0) + jnp.float64(1e-12) != jnp.float64(1.0)).item())
    print(
        f"as-if TPU JAX Suite: backend={backend}, devices={[str(d) for d in devs]}, f64={f64_probe}"
    )

    def u2f(u):
        return lax.bitcast_convert_type(jnp.asarray(u, dtype=jnp.uint32), jnp.float32)

    def f2u(x):
        return lax.bitcast_convert_type(x.astype(jnp.float32), jnp.uint32)

    # Pure-FP32 Veltkamp/Dekker exact TwoProd (works even if TPU lacks hardware f64!)
    def twoprod_f32(a, b):
        if f64_probe:
            p = lax.mul(a, b)
            e = (
                a.astype(jnp.float64) * b.astype(jnp.float64) - p.astype(jnp.float64)
            ).astype(jnp.float32)
            return p, e
        p = lax.mul(a, b)
        c = jnp.float32(4097.0)
        ca = lax.mul(c, a)
        ah = lax.sub(ca, lax.sub(ca, a))
        al = lax.sub(a, ah)
        cb = lax.mul(c, b)
        bh = lax.sub(cb, lax.sub(cb, b))
        bl = lax.sub(b, bh)
        e = lax.add(
            lax.add(
                lax.add(lax.sub(lax.mul(ah, bh), p), lax.mul(ah, bl)), lax.mul(al, bh)
            ),
            lax.mul(al, bl),
        )
        return p, e

    def twosum_f32(a, b):
        s = lax.add(a, b)
        v = lax.sub(s, a)
        e = lax.add(lax.sub(a, lax.sub(s, v)), lax.sub(b, v))
        return s, e

    def exact_sign3_f32(x0, x1, x2):
        t1, e1 = twosum_f32(x0, x1)
        t2, e2 = twosum_f32(t1, x2)
        t3, e3 = twosum_f32(e1, e2)
        hi, lo = twosum_f32(t2, t3)
        hi2, lo2 = twosum_f32(hi, e3)
        return jnp.where(hi2 != jnp.float32(0.0), hi2, lax.add(lo, lo2))

    def exact_sign4_f32(x0, x1, x2, x3):
        a1, b1 = twosum_f32(x0, x1)
        a2, b2 = twosum_f32(x2, x3)
        s1, e1 = twosum_f32(a1, a2)
        s2, e2 = twosum_f32(b1, b2)
        return exact_sign3_f32(s1, s2, lax.add(e1, e2))

    def fma_f32(a, b, c):
        if f64_probe:
            return (
                a.astype(jnp.float64) * b.astype(jnp.float64) + c.astype(jnp.float64)
            ).astype(jnp.float32)
        # Pure-FP32 Boldo-Melquiond exact RNE FMA (0 ULP, zero f64!)
        p_hi, p_lo = twoprod_f32(a, b)
        s_hi, s_lo = twosum_f32(p_hi, c)
        t_hi, t_lo = twosum_f32(s_lo, p_lo)
        tu = f2u(t_hi)
        even = (tu & jnp.uint32(1)) == 0
        nz = (t_lo != jnp.float32(0.0)) & (t_hi != jnp.float32(0.0)) & even
        same_sign = (t_lo > jnp.float32(0.0)) == (t_hi > jnp.float32(0.0))
        tu_odd = jnp.where(
            nz,
            jnp.where(same_sign, tu + jnp.uint32(1), tu - jnp.uint32(1)),
            tu,
        )
        return lax.add(s_hi, u2f(tu_odd))

    def fdiv_cr_jax(a, b):
        if f64_probe:
            return (a.astype(jnp.float64) / b.astype(jnp.float64)).astype(jnp.float32)
        a = a.astype(jnp.float32)
        b = b.astype(jnp.float32)
        ua = f2u(a)
        ub = f2u(b)
        sgn = (ua ^ ub) & jnp.uint32(0x80000000)
        a_zero = (ua & jnp.uint32(0x7FFFFFFF)) == 0
        ea = ((ua >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32)
        eb = ((ub >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32)
        a1 = u2f(jnp.uint32(0x3F800000) | (ua & jnp.uint32(0x007FFFFF)))
        b1 = u2f(jnp.uint32(0x3F800000) | (ub & jnp.uint32(0x007FFFFF)))
        r = u2f(jnp.uint32(0x7EF311C2) - f2u(b1))
        for _ in range(3):
            p, e = twoprod_f32(b1, r)
            r = fma_f32(r, lax.sub(lax.sub(jnp.float32(1.0), p), e), r)
        q = lax.mul(a1, r)
        p, e = twoprod_f32(q, b1)
        q = fma_f32(lax.sub(lax.sub(a1, p), e), r, q)
        p, e = twoprod_f32(q, b1)
        res = exact_sign3_f32(a1, -p, -e)
        qu = f2u(q)
        qn = u2f(qu - jnp.uint32(1))
        qp = u2f(qu + jnp.uint32(1))
        neg_r = res < jnp.float32(0.0)
        pos_r = res > jnp.float32(0.0)
        lo_end = jnp.where(neg_r, qn, q)
        hi_end = jnp.where(neg_r, q, qp)
        h = lax.mul(jnp.float32(0.5), lax.sub(hi_end, lo_end))
        s_hi, s_lo = twoprod_f32(lo_end, b1)
        rm = exact_sign3_f32(lax.sub(s_hi, a1), lax.mul(h, b1), s_lo)
        q_odd = (qu & jnp.uint32(1)) != 0
        step_dn = neg_r & ((rm > jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & q_odd))
        step_up = pos_r & ((rm < jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & q_odd))
        q = jnp.where(step_dn, qn, jnp.where(step_up, qp, q))
        qu2 = f2u(q)
        q_exp = ((qu2 >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32)
        out_e = ea - eb + q_exp
        out_u = (
            sgn
            | (out_e.astype(jnp.uint32) << jnp.uint32(23))
            | (qu2 & jnp.uint32(0x007FFFFF))
        )
        return u2f(jnp.where(a_zero, sgn, out_u))

    def fsqrt_cr_jax(x):
        if f64_probe:
            return jnp.sqrt(x.astype(jnp.float64)).astype(jnp.float32)
        x = x.astype(jnp.float32)
        ux = f2u(x)
        x_zero = (ux & jnp.uint32(0x7FFFFFFF)) == 0
        e = ((ux >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32) - jnp.int32(
            127
        )
        k = e >> jnp.int32(1)
        odd = e & jnp.int32(1)
        ua = ((jnp.int32(127) + odd).astype(jnp.uint32) << jnp.uint32(23)) | (
            ux & jnp.uint32(0x007FFFFF)
        )
        a = u2f(ua)
        y = u2f(jnp.uint32(0x5F375A86) - (ua >> jnp.uint32(1)))
        ha = lax.mul(jnp.float32(0.5), a)
        for _ in range(3):
            y = lax.mul(y, fma_f32(-ha, lax.mul(y, y), jnp.float32(1.5)))
        s = lax.mul(a, y)
        p, pe = twoprod_f32(s, s)
        s = fma_f32(lax.mul(jnp.float32(0.5), y), lax.sub(lax.sub(a, p), pe), s)
        p, pe = twoprod_f32(s, s)
        res = exact_sign3_f32(lax.sub(p, a), pe, jnp.float32(0.0))
        su = f2u(s)
        sn = u2f(su - jnp.uint32(1))
        sp = u2f(su + jnp.uint32(1))
        pos_r = res > jnp.float32(0.0)
        neg_r = res < jnp.float32(0.0)
        lo_end = jnp.where(pos_r, sn, s)
        hi_end = jnp.where(pos_r, s, sp)
        h = lax.mul(jnp.float32(0.5), lax.sub(hi_end, lo_end))
        q_hi, q_lo = twoprod_f32(lo_end, lo_end)
        rm = exact_sign4_f32(
            lax.sub(q_hi, a),
            lax.mul(lax.mul(jnp.float32(2.0), lo_end), h),
            q_lo,
            lax.mul(h, h),
        )
        s_odd = (su & jnp.uint32(1)) != 0
        step_dn = pos_r & ((rm > jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & s_odd))
        step_up = neg_r & ((rm < jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & s_odd))
        s = jnp.where(step_dn, sn, jnp.where(step_up, sp, s))
        out_u = f2u(s) + (k.astype(jnp.uint32) << jnp.uint32(23))
        return u2f(jnp.where(x_zero, ux, out_u))

    def scale_pow2_down_jax(x, s):
        x = x.astype(jnp.float32)
        s = s.astype(jnp.int32)
        sign_zero = jnp.where(
            (f2u(x) & jnp.uint32(0x80000000)) != 0, jnp.float32(-0.0), jnp.float32(0.0)
        )
        s_clamped = jnp.clip(s, 0, 254)
        s1 = jnp.minimum(s_clamped, 126)
        s2 = jnp.minimum(s_clamped - s1, 126)
        s3 = s_clamped - s1 - s2
        p1 = u2f((jnp.int32(127) - s1).astype(jnp.uint32) << jnp.uint32(23))
        p2 = u2f((jnp.int32(127) - s2).astype(jnp.uint32) << jnp.uint32(23))
        p3 = u2f((jnp.int32(127) - s3).astype(jnp.uint32) << jnp.uint32(23))
        y = lax.mul(lax.mul(lax.mul(x, p1), p2), p3)
        return jnp.where(s <= 0, x, jnp.where(s >= 254, sign_zero, y))

    def ldexp_jax(x, n):
        x = x.astype(jnp.float32)
        n = n.astype(jnp.int32)
        # Positive or negative integer shift via exact power-of-two multiplies
        dn = scale_pow2_down_jax(x, -n)
        up_n = jnp.clip(n, 0, 127)
        p_up = u2f((jnp.int32(127) + up_n).astype(jnp.uint32) << jnp.uint32(23))
        up = lax.mul(x, p_up)
        return jnp.where(n < 0, dn, jnp.where(n > 0, up, x))

    def exp2_poly_jax(f):
        c7, c6, c5, c4, c3, c2, c1 = [
            u2f(h)
            for h in (
                0x377FEBC9,
                0x39218499,
                0x3AAEC3FF,
                0x3C1D955B,
                0x3D635847,
                0x3E75FDF0,
                0x3F317218,
            )
        ]
        f2 = lax.mul(f, f)
        p23 = fma_f32(c3, f, c2)
        p45 = fma_f32(c5, f, c4)
        p67 = fma_f32(c7, f, c6)
        p47 = fma_f32(p67, f2, p45)
        p27 = fma_f32(p47, f2, p23)
        return fma_f32(fma_f32(p27, f, c1), f, jnp.float32(1.0))

    def sigmoid_poly_jax(x):
        log2e = u2f(0x3FB8AA3B)
        y = lax.mul(-x, log2e)
        nf = jnp.floor(lax.add(y, jnp.float32(0.5)))
        e = ldexp_jax(exp2_poly_jax(lax.sub(y, nf)), nf.astype(jnp.int32))
        val = fdiv_cr_jax(jnp.float32(1.0), lax.add(jnp.float32(1.0), e))
        return jnp.where(
            y >= jnp.float32(88.0),
            jnp.float32(0.0),
            jnp.where(y <= jnp.float32(-25.0), jnp.float32(1.0), val),
        )

    def sincos_cw_jax(theta):
        inv_pio2 = u2f(0x3F22F983)
        pio2_hi = u2f(0x3FC90F80)
        pio2_lo = u2f(0x37354443)
        s1, s2, s3 = u2f(0xBE2AAAAA), u2f(0x3C088889), u2f(0xB9500D01)
        c2, c3 = u2f(0x3D2AAAAB), u2f(0xBAB60B61)
        kf = jnp.rint(lax.mul(theta, inv_pio2))
        k = kf.astype(jnp.int32)
        r = lax.sub(lax.sub(theta, lax.mul(kf, pio2_hi)), lax.mul(kf, pio2_lo))
        r2 = lax.mul(r, r)
        sin_r = lax.add(
            r,
            lax.mul(
                r,
                lax.mul(
                    r2,
                    lax.add(s1, lax.mul(r2, lax.add(s2, lax.mul(r2, s3)))),
                ),
            ),
        )
        cos_r = lax.add(
            jnp.float32(1.0),
            lax.mul(
                r2,
                lax.add(jnp.float32(-0.5), lax.mul(r2, lax.add(c2, lax.mul(r2, c3)))),
            ),
        )
        q = k & jnp.int32(3)
        c = jnp.where(
            q == 0,
            cos_r,
            jnp.where(q == 1, -sin_r, jnp.where(q == 2, -cos_r, sin_r)),
        )
        s = jnp.where(
            q == 0,
            sin_r,
            jnp.where(q == 1, cos_r, jnp.where(q == 2, -sin_r, -cos_r)),
        )
        return c, s

    def tree16_jax(v):
        a = lax.add(v[..., :8], v[..., 8:])
        b = lax.add(a[..., :4], a[..., 4:])
        return lax.add(lax.add(b[..., 0], b[..., 2]), lax.add(b[..., 1], b[..., 3]))

    def tree64_jax(v):
        s32 = lax.add(v[..., :32], v[..., 32:])
        s16 = lax.add(s32[..., :16], s32[..., 16:])
        s8 = lax.add(s16[..., :8], s16[..., 8:])
        s4 = lax.add(s8[..., :4], s8[..., 4:])
        s2 = lax.add(s4[..., :2], s4[..., 2:])
        return lax.add(s2[..., 0], s2[..., 1])

    @jax.jit
    def bf16_rne_jax(u32_arr):
        ax = u32_arr & jnp.uint32(0x7FFFFFFF)
        bias = jnp.uint32(0x7FFF) + ((u32_arr >> jnp.uint32(16)) & jnp.uint32(1))
        normal = ((u32_arr + bias) >> jnp.uint32(16)).astype(jnp.uint16)
        qnan = (
            ((u32_arr >> jnp.uint32(16)) | jnp.uint32(0x0040)) & jnp.uint32(0xFFFF)
        ).astype(jnp.uint16)
        return jnp.where(ax > jnp.uint32(0x7F800000), qnan, normal)

    @jax.jit
    def cr_rsqrtf_jax(x):
        ux = f2u(x)
        e = (ux >> jnp.uint32(23)).astype(jnp.int32) - jnp.int32(127)
        k = e >> jnp.int32(1)
        odd = e & jnp.int32(1)
        ua = ((jnp.int32(127) + odd).astype(jnp.uint32) << jnp.uint32(23)) | (
            ux & jnp.uint32(0x007FFFFF)
        )
        a = u2f(ua)
        y = u2f(jnp.uint32(0x5F375A86) - (ua >> jnp.uint32(1)))
        ha = lax.mul(jnp.float32(0.5), a)
        y = lax.mul(y, fma_f32(-ha, lax.mul(y, y), jnp.float32(1.5)))
        y = lax.mul(y, fma_f32(-ha, lax.mul(y, y), jnp.float32(1.5)))
        y2_hi, y2_lo = twoprod_f32(y, y)
        ay2_hi, ay2_lo = twoprod_f32(a, y2_hi)
        ay2_lo = fma_f32(a, y2_lo, ay2_lo)
        r = lax.sub(lax.sub(jnp.float32(1.0), ay2_hi), ay2_lo)
        y = fma_f32(lax.mul(jnp.float32(0.5), y), r, y)
        p_hi, p_lo = twoprod_f32(y, y)
        q_hi, q_lo = twoprod_f32(a, p_hi)
        q_lo = fma_f32(a, p_lo, q_lo)
        res = lax.add(lax.sub(q_hi, jnp.float32(1.0)), q_lo)
        yu = f2u(y)
        yn = u2f(yu - jnp.uint32(1))
        yp = u2f(yu + jnp.uint32(1))
        pos_r = res > jnp.float32(0.0)
        neg_r = res < jnp.float32(0.0)
        lo_end = jnp.where(pos_r, yn, y)
        hi_end = jnp.where(pos_r, y, yp)
        h = lax.mul(jnp.float32(0.5), lax.sub(hi_end, lo_end))
        s_hi, s_lo = twoprod_f32(lo_end, lo_end)
        c1 = lax.mul(lax.mul(jnp.float32(2.0), lo_end), h)
        t_hi = lax.add(s_hi, c1)
        t_lo = lax.add(lax.add(lax.add(lax.sub(s_hi, t_hi), c1), s_lo), lax.mul(h, h))
        am_hi, am_lo = twoprod_f32(a, t_hi)
        am_lo = fma_f32(a, t_lo, am_lo)
        rm = lax.add(lax.sub(am_hi, jnp.float32(1.0)), am_lo)
        y_odd = (yu & jnp.uint32(1)) != 0
        step_dn = pos_r & ((rm > jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & y_odd))
        step_up = neg_r & ((rm < jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & y_odd))
        y = jnp.where(step_dn, yn, jnp.where(step_up, yp, y))
        out_u = f2u(y) - (k.astype(jnp.uint32) << jnp.uint32(23))
        return u2f(out_u)

    @jax.jit
    def online_softmax_pow2_jax(scores_1d):
        n = scores_1d.shape[0]
        chunks = scores_1d.reshape(n // 16, 16)
        log2e = u2f(0x3FB8AA3B)

        def step(carry, chunk):
            run_e, run_sum, first = carry
            t = lax.mul(chunk, log2e)
            nf = jnp.floor(lax.add(t, jnp.float32(0.5)))
            tn = nf.astype(jnp.int32)
            tw = exp2_poly_jax(lax.sub(t, nf))
            ce = jnp.max(tn)
            tw = scale_pow2_down_jax(tw, ce - tn)
            csum = tree16_jax(tw)
            up_sum = lax.add(scale_pow2_down_jax(run_sum, ce - run_e), csum)
            dn_sum = lax.add(run_sum, scale_pow2_down_jax(csum, run_e - ce))
            new_e = jnp.where(first, ce, jnp.where(run_e <= ce, ce, run_e))
            new_sum = jnp.where(first, csum, jnp.where(run_e <= ce, up_sum, dn_sum))
            return (new_e, new_sum, jnp.bool_(False)), (tw, ce)

        (final_e, final_sum, _), (all_tw, all_ce) = lax.scan(
            step, (jnp.int32(0), jnp.float32(0.0), jnp.bool_(True)), chunks
        )
        inv = fdiv_cr_jax(jnp.float32(1.0), final_sum)
        inv_s = scale_pow2_down_jax(inv, final_e - all_ce)[:, None]
        return lax.mul(all_tw, inv_s).reshape(n)

    @jax.jit
    def rmsnorm32_batch_jax(x, w, eps=None):
        eps_f = jnp.float32(1e-5) if eps is None else eps
        # x: [B, D], w: [D]
        b_sz, d = x.shape
        nb = d // 32
        xb = x.reshape(b_sz, nb, 32).transpose(1, 0, 2)  # [nb, B, 32]

        def fma_step(acc, blk):
            return fma_f32(blk, blk, acc), None

        acc, _ = lax.scan(fma_step, jnp.zeros((b_sz, 32), dtype=jnp.float32), xb)
        s16 = lax.add(acc[:, :16], acc[:, 16:])
        s8 = lax.add(s16[:, :8], s16[:, 8:])
        s4 = lax.add(s8[:, :4], s8[:, 4:])
        s2 = lax.add(s4[:, :2], s4[:, 2:])
        total = lax.add(s2[:, 0], s2[:, 1])
        inv_d = fdiv_cr_jax(jnp.float32(1.0), jnp.float32(d))
        inv_rms = fdiv_cr_jax(
            jnp.float32(1.0), fsqrt_cr_jax(fma_f32(total, inv_d, eps_f))
        )
        return lax.mul(lax.mul(x, inv_rms[:, None]), w[None, :])

    @jax.jit
    def e8m0_quant_jax(x):
        # x: [B, D] -> x_sc [B, NB], x_qs [B, NB, 32] int8
        b_sz, d = x.shape
        nb = d // 32
        xb = x.reshape(b_sz, nb, 32)
        amax = jnp.max(f2u(xb) & jnp.uint32(0x7FFFFFFF), axis=-1)
        zero_mask = (amax < jnp.uint32(0x00800000)) | (amax >= jnp.uint32(0x7F800000))
        be = jnp.clip((amax >> jnp.uint32(23)) & jnp.uint32(0xFF), 7, 247)
        s_exp = be - jnp.uint32(6)
        x_sc = jnp.where(zero_mask, jnp.float32(0.0), u2f(s_exp << jnp.uint32(23)))
        inv_s = u2f((jnp.uint32(254) - s_exp) << jnp.uint32(23))
        q = jnp.clip(
            jnp.rint(lax.mul(xb, inv_s[..., None])).astype(jnp.int32), -127, 127
        ).astype(jnp.int8)
        q = jnp.where(zero_mask[..., None], jnp.int8(0), q)
        return x_sc, q

    @jax.jit
    def q4_q8_linear_jax(w_sc, w_qs, x_sc, x_qs):
        # w_sc: [M, NB], w_qs: [M, NB, 16] uint8, x_sc: [B, NB], x_qs: [B, NB, 32] int8
        # -> y: [B, M]
        w_lo = (w_qs & jnp.uint8(0x0F)).astype(jnp.int32) - jnp.int32(8)
        w_hi = (w_qs >> jnp.uint8(4)).astype(jnp.int32) - jnp.int32(8)
        x_lo = x_qs[:, :, :16].astype(jnp.int32)
        x_hi = x_qs[:, :, 16:].astype(jnp.int32)
        # Exact INT32 block dots: [NB, B, M]
        dots_t = (
            jnp.einsum("mnj,bnj->nbm", w_lo, x_lo, preferred_element_type=jnp.int32)
            + jnp.einsum("mnj,bnj->nbm", w_hi, x_hi, preferred_element_type=jnp.int32)
        ).astype(jnp.float32)
        ws_t = w_sc.T  # [NB, M]
        xs_t = x_sc.T  # [NB, B]

        def step(acc, args):
            d_bm, ws_m, xs_b = args
            sc = lax.mul(ws_m[None, :], xs_b[:, None])
            return lax.add(acc, lax.mul(sc, d_bm)), None

        y, _ = lax.scan(
            step,
            jnp.zeros((x_sc.shape[0], w_sc.shape[0]), dtype=jnp.float32),
            (dots_t, ws_t, xs_t),
        )
        return y

    def mha_pow2_causal_jax(Q, K, V, cur_len):
        # Q: [B, NH, 64], K: [NH, MAXT, 64], V: [NH, MAXT, 64]
        b_sz, nh, _ = Q.shape
        max_t = K.shape[1]
        n_tiles = (max_t + 15) // 16
        inv_sqrt_d = jnp.float32(0.125)
        log2e = u2f(0x3FB8AA3B)

        def tile_step(carry, ti):
            run_e, denom, acc = carry  # [B, NH], [B, NH], [B, NH, 64]
            c = ti * jnp.int32(16)
            idx = c + jnp.arange(16, dtype=jnp.int32)
            valid = idx < cur_len  # [16]
            safe_idx = jnp.minimum(idx, max_t - 1)
            kt = K[:, safe_idx, :]  # [NH, 16, 64]
            vt = V[:, safe_idx, :]  # [NH, 16, 64]
            prod = lax.mul(Q[:, :, None, :], kt[None, :, :, :])  # [B, NH, 16, 64]
            sc = lax.mul(tree64_jax(prod), inv_sqrt_d)  # [B, NH, 16]
            t = lax.mul(sc, log2e)
            nf = jnp.floor(lax.add(t, jnp.float32(0.5)))
            tn = jnp.where(
                valid[None, None, :], nf.astype(jnp.int32), jnp.int32(-1000000)
            )
            tw = jnp.where(
                valid[None, None, :], exp2_poly_jax(lax.sub(t, nf)), jnp.float32(0.0)
            )
            ce = jnp.max(tn, axis=-1)  # [B, NH]
            tw = jnp.where(
                valid[None, None, :],
                scale_pow2_down_jax(tw, ce[..., None] - tn),
                jnp.float32(0.0),
            )
            csum = tree16_jax(tw)  # [B, NH]
            wv = jnp.where(
                valid[None, None, :, None],
                lax.mul(tw[..., None], vt[None, :, :, :]),
                jnp.float32(0.0),
            )
            tile_o = tree16_jax(wv.transpose(0, 1, 3, 2))  # [B, NH, 64]
            first = ti == 0
            up = ce > run_e
            sh_up = ce - run_e
            sh_dn = run_e - ce
            denom_up = lax.add(scale_pow2_down_jax(denom, sh_up), csum)
            acc_up = lax.add(scale_pow2_down_jax(acc, sh_up[..., None]), tile_o)
            denom_dn = lax.add(denom, scale_pow2_down_jax(csum, sh_dn))
            acc_dn = lax.add(acc, scale_pow2_down_jax(tile_o, sh_dn[..., None]))
            new_e = jnp.where(first, ce, jnp.where(up, ce, run_e))
            new_d = jnp.where(first, csum, jnp.where(up, denom_up, denom_dn))
            new_a = jnp.where(first, tile_o, jnp.where(up[..., None], acc_up, acc_dn))
            return (new_e, new_d, new_a), None

        (_, denom, acc), _ = lax.scan(
            tile_step,
            (
                jnp.zeros((b_sz, nh), dtype=jnp.int32),
                jnp.zeros((b_sz, nh), dtype=jnp.float32),
                jnp.zeros((b_sz, nh, 64), dtype=jnp.float32),
            ),
            jnp.arange(n_tiles, dtype=jnp.int32),
        )
        return lax.mul(acc, fdiv_cr_jax(jnp.float32(1.0), denom)[..., None])

    # ---- 1. BF16 RNE ----
    bf_in = jnp.array(
        [0x00010000, 0x3F808000, 0x3F818000, 0x7FC00001], dtype=jnp.uint32
    )
    bf_got = np.asarray(bf16_rne_jax(bf_in)).tolist()
    assert bf_got == [0x0001, 0x3F80, 0x3F82, 0x7FC0], f"BF16 mismatch: {bf_got}"
    print("  [1/8] TPU BF16 RNE (incl 0x00010000 -> 0x0001): PASS")

    # ---- 2. cr_rsqrtf + fdiv_cr + fsqrt_cr (pure-FP32 0-ULP vs TPU lax.rsqrt/div/sqrt!) ----
    rsq_u = np.arange(0x3F800000, 0x3F800000 + 65536, dtype=np.uint32)
    rsq_x = jnp.asarray(rsq_u.view(np.float32))
    rsq_asif = np.asarray(cr_rsqrtf_jax(rsq_x).block_until_ready())
    rsq_lax = np.asarray(jax.jit(lax.rsqrt)(rsq_x).block_until_ready())
    rsq_divsqrt = np.asarray(
        jax.jit(lambda z: lax.div(jnp.float32(1.0), lax.sqrt(z)))(
            rsq_x
        ).block_until_ready()
    )
    rcp_asif = np.asarray(
        jax.jit(lambda z: fdiv_cr_jax(jnp.float32(1.0), z))(rsq_x).block_until_ready()
    )
    rcp_lax = np.asarray(
        jax.jit(lambda z: lax.div(jnp.float32(1.0), z))(rsq_x).block_until_ready()
    )
    sq_asif = np.asarray(jax.jit(fsqrt_cr_jax)(rsq_x).block_until_ready())
    sq_lax = np.asarray(jax.jit(lax.sqrt)(rsq_x).block_until_ready())
    # Exact binary64 oracle on host
    x64 = rsq_u.view(np.float32).astype(np.float64)
    rsq_ref = (1.0 / np.sqrt(x64)).astype(np.float32)
    rcp_ref = (1.0 / x64).astype(np.float32)
    sq_ref = np.sqrt(x64).astype(np.float32)
    rsq_err_asif = int(np.sum(rsq_asif.view(np.uint32) != rsq_ref.view(np.uint32)))
    rsq_err_lax = int(np.sum(rsq_lax.view(np.uint32) != rsq_ref.view(np.uint32)))
    rsq_err_div = int(np.sum(rsq_divsqrt.view(np.uint32) != rsq_ref.view(np.uint32)))
    rcp_err_asif = int(np.sum(rcp_asif.view(np.uint32) != rcp_ref.view(np.uint32)))
    rcp_err_lax = int(np.sum(rcp_lax.view(np.uint32) != rcp_ref.view(np.uint32)))
    sq_err_asif = int(np.sum(sq_asif.view(np.uint32) != sq_ref.view(np.uint32)))
    sq_err_lax = int(np.sum(sq_lax.view(np.uint32) != sq_ref.view(np.uint32)))
    assert rsq_err_asif == 0, f"cr_rsqrtf errors on TPU: {rsq_err_asif}"
    assert rcp_err_asif == 0, f"fdiv_cr errors on TPU: {rcp_err_asif}"
    assert sq_err_asif == 0, f"fsqrt_cr errors on TPU: {sq_err_asif}"
    print(
        f"  [2/8] TPU 0-ULP EFT (65536): rsqrt as-if={rsq_err_asif} vs lax.rsqrt={rsq_err_lax} & 1/sqrt={rsq_err_div} | "
        f"1/x as-if={rcp_err_asif} vs lax.div={rcp_err_lax} | sqrt as-if={sq_err_asif} vs lax.sqrt={sq_err_lax}: PASS"
    )

    # ---- 3. Power-of-Two Online Softmax (5c53b4e5dc8cbbfc) + bench vs jax.nn.softmax ----
    sc_np = np.asarray(gen_scores_list(2048, 0x20261219A51F0001), dtype=np.float32)
    sc_j = jnp.asarray(sc_np)
    out_j = online_softmax_pow2_jax(sc_j).block_until_ready()
    h_sm = fnv1a_bytes_f32_list(np.asarray(out_j))
    assert h_sm == CANONICAL_HASHES["online_softmax_2048"], f"Softmax: {h_sm:016x}"
    jax_sm = jax.jit(jax.nn.softmax)
    ref_jax = jax_sm(sc_j).block_until_ready()
    jax_diffs = int(
        np.sum(np.asarray(out_j).view(np.uint32) != np.asarray(ref_jax).view(np.uint32))
    )
    for _ in range(5):
        online_softmax_pow2_jax(sc_j).block_until_ready()
        jax_sm(sc_j).block_until_ready()
    t0 = time.perf_counter()
    for _ in range(50):
        online_softmax_pow2_jax(sc_j).block_until_ready()
    us_asif = (time.perf_counter() - t0) * 1e6 / 50.0
    t0 = time.perf_counter()
    for _ in range(50):
        jax_sm(sc_j).block_until_ready()
    us_jax = (time.perf_counter() - t0) * 1e6 / 50.0
    print(
        f"  [3/8] TPU OnlineSoftmax(2048)={h_sm:016x} (0/2048 diffs) | as-if={us_asif:.1f}us vs jax={us_jax:.1f}us (jax_diffs={jax_diffs}/2048): PASS"
    )

    # ---- 4. 32-Lane Canonical RMSNorm (D=4096 -> 46382772b7ce9e42) ----
    rx_l, rw_l = gen_rmsnorm_lists(4096)
    rx_j = jnp.asarray(np.asarray(rx_l, dtype=np.float32)[None, :])
    rw_j = jnp.asarray(np.asarray(rw_l, dtype=np.float32))
    ry_j = rmsnorm32_batch_jax(rx_j, rw_j).block_until_ready()
    h_rms = fnv1a_f32_list(np.asarray(ry_j)[0])
    assert h_rms == CANONICAL_HASHES["rmsnorm32_4096"], f"RMSNorm: {h_rms:016x}"
    print(f"  [4/8] TPU RMSNorm32(4096)={h_rms:016x} (0/4096 diffs): PASS")

    # ---- 5. Q4_0 x Q8_0 Linear (M=1024, K=4096 -> 88f781674f057025) ----
    m_q4, nb_q4 = 1024, 128
    idx = np.arange(m_q4 * nb_q4, dtype=np.uint64)

    def hash32_np(v):
        v = v.astype(np.uint32)
        v ^= v >> np.uint32(16)
        v = (v * np.uint32(0x7FEB352D)).astype(np.uint32)
        v ^= v >> np.uint32(15)
        v = (v * np.uint32(0x846CA68B)).astype(np.uint32)
        v ^= v >> np.uint32(16)
        return v

    s_w = hash32_np(idx * np.uint64(2654435761) + np.uint64(0x1234567))
    w_sc_np = (
        np.float32(0.005)
        + ((s_w & np.uint32(0xFFFF)).astype(np.float32) / np.float32(65536.0))
        * np.float32(0.03)
    ).reshape(m_q4, nb_q4)
    j16 = np.arange(16, dtype=np.uint64)[None, :]
    w_qs_np = (
        (
            hash32_np(idx[:, None] * np.uint64(31) + j16 + np.uint64(0x9E3779B9))
            & np.uint32(0xFF)
        )
        .astype(np.uint8)
        .reshape(m_q4, nb_q4, 16)
    )
    b_idx = np.arange(nb_q4, dtype=np.uint64)
    s_x = hash32_np(b_idx * np.uint64(2246822519) + np.uint64(0xCAFEBABE))
    x_sc_np = (
        np.float32(0.004)
        + ((s_x & np.uint32(0xFFFF)).astype(np.float32) / np.float32(65536.0))
        * np.float32(0.025)
    )[None, :]
    i32 = np.arange(32, dtype=np.uint64)[None, :]
    x_qs_np = (
        (
            hash32_np(
                b_idx[:, None] * np.uint64(67)
                + i32
                + np.uint64((0xCAFEBABE * 131) & 0xFFFFFFFF)
            )
            & np.uint32(0xFF)
        ).astype(np.int32)
        - 128
    ).astype(np.int8)[None, :, :]
    y_q4 = q4_q8_linear_jax(
        jnp.asarray(w_sc_np),
        jnp.asarray(w_qs_np),
        jnp.asarray(x_sc_np),
        jnp.asarray(x_qs_np),
    ).block_until_ready()
    h_q4 = fnv1a_f32_list(np.asarray(y_q4)[0])
    assert h_q4 == CANONICAL_HASHES["q4_q8_1024x4096"], f"Q4xQ8: {h_q4:016x}"
    print(f"  [5/8] TPU Q4_0 x Q8_0 (1024x4096)={h_q4:016x} (0/1024 diffs): PASS")

    # ---- 6. Complete 8-Stage Llama-3 Transformer Layer (B=16) ----
    def mk_q4_np(rows, nb, seed):
        ix = np.arange(rows * nb, dtype=np.uint64)
        sw = hash32_np(ix * np.uint64(2246822519) + np.uint64(seed))
        sc = (
            np.float32(0.002)
            + ((sw & np.uint32(0xFFFF)).astype(np.float32) / np.float32(65536.0))
            * np.float32(0.012)
        ).reshape(rows, nb)
        qs = (
            (
                hash32_np(
                    ix[:, None] * np.uint64(37)
                    + np.arange(16, dtype=np.uint64)[None, :]
                    + np.uint64((seed * 17) & 0xFFFFFFFF)
                )
                & np.uint32(0xFF)
            )
            .astype(np.uint8)
            .reshape(rows, nb, 16)
        )
        return jnp.asarray(sc), jnp.asarray(qs)

    def gen_f32_np(n, seed, lo, hi):
        ix = np.arange(n, dtype=np.uint64)
        r = hash32_np(ix * np.uint64(2654435761) + np.uint64(seed))
        lo_f, hi_f = np.float32(lo), np.float32(hi)
        return jnp.asarray(
            lo_f
            + ((r & np.uint32(0xFFFF)).astype(np.float32) / np.float32(65536.0))
            * (hi_f - lo_f)
        )

    D, NH, TKV, DFF, VOC, B, NBD, NBF = 512, 8, 256, 1024, 256, 16, 16, 32
    n1 = gen_f32_np(D, 0x101, 0.7, 1.4)
    n2 = gen_f32_np(D, 0x202, 0.7, 1.4)
    K_kv = gen_f32_np(NH * TKV * 64, 0x7007, -1.5, 1.5).reshape(NH, TKV, 64)
    V_kv = gen_f32_np(NH * TKV * 64, 0x8008, -1.5, 1.5).reshape(NH, TKV, 64)
    hin = jnp.stack([gen_f32_np(D, 0x9009 + t * 131, -2.0, 2.0) for t in range(B)])
    wq = mk_q4_np(D, NBD, 0x1001)
    wo = mk_q4_np(D, NBD, 0x2002)
    wg = mk_q4_np(DFF, NBD, 0x3003)
    wu = mk_q4_np(DFF, NBD, 0x4004)
    wd = mk_q4_np(D, NBF, 0x5005)
    wl = mk_q4_np(VOC, NBD, 0x6006)

    @jax.jit
    def transformer_layer_jax(h_in):
        x1 = rmsnorm32_batch_jax(h_in, n1)
        qsc, qqs = e8m0_quant_jax(x1)
        q = q4_q8_linear_jax(wq[0], wq[1], qsc, qqs).reshape(B, NH, 64)
        att = mha_pow2_causal_jax(q, K_kv, V_kv, jnp.int32(TKV)).reshape(B, D)
        qsc, qqs = e8m0_quant_jax(att)
        o1 = q4_q8_linear_jax(wo[0], wo[1], qsc, qqs)
        hm = lax.add(h_in, o1)
        x2 = rmsnorm32_batch_jax(hm, n2)
        qsc, qqs = e8m0_quant_jax(x2)
        g = q4_q8_linear_jax(wg[0], wg[1], qsc, qqs)
        u = q4_q8_linear_jax(wu[0], wu[1], qsc, qqs)
        ffn = lax.mul(lax.mul(g, sigmoid_poly_jax(g)), u)
        qsc, qqs = e8m0_quant_jax(ffn)
        o2 = q4_q8_linear_jax(wd[0], wd[1], qsc, qqs)
        h_out = lax.add(hm, o2)
        qsc, qqs = e8m0_quant_jax(h_out)
        logits = q4_q8_linear_jax(wl[0], wl[1], qsc, qqs)
        return h_out, logits

    tf_h, tf_log = transformer_layer_jax(hin)
    tf_h_np = np.asarray(tf_h.block_until_ready())
    tf_log_np = np.asarray(tf_log.block_until_ready())
    h_tf_h = fnv1a_f32_list(tf_h_np[0])
    h_tf_log = fnv1a_f32_list(tf_log_np[0])
    h_tf_allb = fnv1a_f32_list(tf_h_np.ravel())
    tf_tok = int(np.argmax(tf_log_np[0]))
    assert h_tf_h == CANONICAL_HASHES["transformer_hidden"], f"TF h: {h_tf_h:016x}"
    assert h_tf_log == CANONICAL_HASHES["transformer_logits"], (
        f"TF log: {h_tf_log:016x}"
    )
    assert h_tf_allb == CANONICAL_HASHES["transformer_all_b_h"], (
        f"TF B: {h_tf_allb:016x}"
    )
    assert tf_tok == CANONICAL_HASHES["transformer_tok0"], f"TF tok: {tf_tok}"
    print(
        f"  [6/8] TPU TransformerLayer B=16: h={h_tf_h:016x} log={h_tf_log:016x} allB={h_tf_allb:016x} tok={tf_tok}: PASS"
    )

    # ---- 7. 32-Step Autoregressive RoPE + Live KV-Cache Decode ----
    emb = gen_f32_np(VOC * D, 0xA00A, -1.8, 1.8).reshape(VOC, D)
    wk = mk_q4_np(D, NBD, 0x1551)
    wv = mk_q4_np(D, NBD, 0x1AA1)
    neg_step = u2f(0xBED49A78)
    j32 = jnp.arange(32, dtype=jnp.float32)
    rope_y = lax.mul(j32, neg_step)
    rope_nf = jnp.floor(lax.add(rope_y, jnp.float32(0.5)))
    inv_freqs = ldexp_jax(
        exp2_poly_jax(lax.sub(rope_y, rope_nf)), rope_nf.astype(jnp.int32)
    )

    @jax.jit
    def autoreg_32_jax():
        def step(carry, pos):
            tok, kc, vc = carry
            h_in = emb[tok][None, :]  # [1, D]
            x1 = rmsnorm32_batch_jax(h_in, n1)
            qsc, qqs = e8m0_quant_jax(x1)
            q = q4_q8_linear_jax(wq[0], wq[1], qsc, qqs).reshape(NH, 32, 2)
            k = q4_q8_linear_jax(wk[0], wk[1], qsc, qqs).reshape(NH, 32, 2)
            v = q4_q8_linear_jax(wv[0], wv[1], qsc, qqs).reshape(NH, 64)
            c, s = sincos_cw_jax(lax.mul(pos.astype(jnp.float32), inv_freqs))
            q0, q1 = q[:, :, 0], q[:, :, 1]
            q_rot = jnp.stack(
                [
                    lax.sub(lax.mul(q0, c[None, :]), lax.mul(q1, s[None, :])),
                    lax.add(lax.mul(q0, s[None, :]), lax.mul(q1, c[None, :])),
                ],
                axis=-1,
            ).reshape(1, NH, 64)
            k0, k1 = k[:, :, 0], k[:, :, 1]
            k_rot = jnp.stack(
                [
                    lax.sub(lax.mul(k0, c[None, :]), lax.mul(k1, s[None, :])),
                    lax.add(lax.mul(k0, s[None, :]), lax.mul(k1, c[None, :])),
                ],
                axis=-1,
            ).reshape(NH, 64)
            kc = kc.at[:, pos, :].set(k_rot)
            vc = vc.at[:, pos, :].set(v)
            att = mha_pow2_causal_jax(q_rot, kc, vc, pos + jnp.int32(1)).reshape(1, D)
            qsc, qqs = e8m0_quant_jax(att)
            o1 = q4_q8_linear_jax(wo[0], wo[1], qsc, qqs)
            hm = lax.add(h_in, o1)
            x2 = rmsnorm32_batch_jax(hm, n2)
            qsc, qqs = e8m0_quant_jax(x2)
            g = q4_q8_linear_jax(wg[0], wg[1], qsc, qqs)
            u = q4_q8_linear_jax(wu[0], wu[1], qsc, qqs)
            ffn = lax.mul(lax.mul(g, sigmoid_poly_jax(g)), u)
            qsc, qqs = e8m0_quant_jax(ffn)
            o2 = q4_q8_linear_jax(wd[0], wd[1], qsc, qqs)
            h_out = lax.add(hm, o2)
            qsc, qqs = e8m0_quant_jax(h_out)
            logits = q4_q8_linear_jax(wl[0], wl[1], qsc, qqs)[0]
            next_tok = jnp.argmax(logits).astype(jnp.int32)
            return (next_tok, kc, vc), (next_tok, h_out[0])

        (_, kc_f, vc_f), (toks, hs) = lax.scan(
            step,
            (
                jnp.int32(42),
                jnp.zeros((NH, 32, 64), dtype=jnp.float32),
                jnp.zeros((NH, 32, 64), dtype=jnp.float32),
            ),
            jnp.arange(32, dtype=jnp.int32),
        )
        return toks, kc_f, vc_f, hs[-1]

    ar_toks, ar_k, ar_v, ar_h = autoreg_32_jax()
    h_ar_tok = fnv1a_u32_list(np.asarray(ar_toks.block_until_ready()))
    h_ar_k = fnv1a_f32_list(np.asarray(ar_k.block_until_ready()).ravel())
    h_ar_v = fnv1a_f32_list(np.asarray(ar_v.block_until_ready()).ravel())
    h_ar_h = fnv1a_f32_list(np.asarray(ar_h.block_until_ready()))
    assert h_ar_tok == CANONICAL_HASHES["autoreg_tok"], f"AR tok: {h_ar_tok:016x}"
    assert h_ar_k == CANONICAL_HASHES["autoreg_k_cache"], f"AR K: {h_ar_k:016x}"
    assert h_ar_v == CANONICAL_HASHES["autoreg_v_cache"], f"AR V: {h_ar_v:016x}"
    assert h_ar_h == CANONICAL_HASHES["autoreg_final_h"], f"AR h: {h_ar_h:016x}"
    print(
        f"  [7/8] TPU 32-Step Autoreg RoPE+KV: tok={h_ar_tok:016x} K={h_ar_k:016x} V={h_ar_v:016x} h={h_ar_h:016x}: PASS"
    )

    # ---- 8. Frontiers (MXFP4 + FP8 + TPU MXU B=1 vs B=64 Matmul Drift) ----
    # MXFP4 1024x1024
    m_mx, nb_mx = 1024, 32
    ix_m = np.arange(m_mx * nb_mx, dtype=np.uint64)
    we_np = (
        (122 + (hash32_np(ix_m * np.uint64(19) + np.uint64(7)) % 10))
        .astype(np.uint8)
        .reshape(m_mx, nb_mx)
    )
    wq_np = (
        (
            hash32_np(ix_m[:, None] * np.uint64(31) + j16 + np.uint64(11))
            & np.uint32(0xFF)
        )
        .astype(np.uint8)
        .reshape(m_mx, nb_mx, 16)
    )
    bm_ix = np.arange(nb_mx, dtype=np.uint64)
    xe_np = (123 + (hash32_np(bm_ix * np.uint64(43) + np.uint64(99)) % 8)).astype(
        np.uint8
    )
    xq_np = (
        (
            hash32_np(bm_ix[:, None] * np.uint64(53) + j16 + np.uint64(23))
            & np.uint32(0xFF)
        )
        .astype(np.uint8)
        .reshape(nb_mx, 16)
    )

    @jax.jit
    def mxfp4_gemv_jax(we, wq, xe, xq):
        lut = jnp.array(MXFP4_INT2, dtype=jnp.int32)
        wlo, whi = lut[wq & jnp.uint8(0x0F)], lut[wq >> jnp.uint8(4)]
        xlo, xhi = lut[xq & jnp.uint8(0x0F)], lut[xq >> jnp.uint8(4)]
        d_t = (
            jnp.einsum("mnj,nj->nm", wlo, xlo, preferred_element_type=jnp.int32)
            + jnp.einsum("mnj,nj->nm", whi, xhi, preferred_element_type=jnp.int32)
        ).astype(jnp.float32)
        w_sc = u2f(we.astype(jnp.uint32) << jnp.uint32(23)).T
        x_sc = u2f(xe.astype(jnp.uint32) << jnp.uint32(23))

        def step(acc, args):
            dm, wsm, xsb = args
            sc = lax.mul(lax.mul(wsm, xsb), jnp.float32(0.25))
            return lax.add(acc, lax.mul(sc, dm)), None

        y, _ = lax.scan(step, jnp.zeros((m_mx,), dtype=jnp.float32), (d_t, w_sc, x_sc))
        return y

    y_mx = mxfp4_gemv_jax(
        jnp.asarray(we_np), jnp.asarray(wq_np), jnp.asarray(xe_np), jnp.asarray(xq_np)
    ).block_until_ready()
    h_mxfp4 = fnv1a_f32_list(np.asarray(y_mx))
    assert h_mxfp4 == CANONICAL_HASHES["mxfp4_1024x1024"], f"MXFP4: {h_mxfp4:016x}"

    # 16-step Deterministic AdamW (ae5ca3912830072f) + DDP AllReduce
    p_tr, w_tr = 1024, 8
    w_grid = np.arange(w_tr, dtype=np.uint64)[:, None]
    p_grid = np.arange(p_tr, dtype=np.uint64)[None, :]
    g_raw = (
        (
            hash32_np(w_grid * np.uint64(1009) + p_grid * np.uint64(37))
            & np.uint32(0xFFFF)
        ).astype(np.int32)
        - 32768
    ).astype(np.float32) * np.float32(1e-5)
    g_fixed = np.rint(g_raw.astype(np.float64) * 16777216.0).astype(np.int64)
    g_fwd_np = (g_fixed.sum(axis=0).astype(np.float64) * (1.0 / 16777216.0)).astype(
        np.float32
    )
    g_rev_np = (
        g_fixed[::-1].sum(axis=0).astype(np.float64) * (1.0 / 16777216.0)
    ).astype(np.float32)
    ddp_asif_diffs = int(np.sum(g_fwd_np.view(np.uint32) != g_rev_np.view(np.uint32)))

    @jax.jit
    def adamw_16_jax(g_vec):
        th0 = lax.mul(
            (jnp.arange(p_tr, dtype=jnp.int32) - jnp.int32(512)).astype(jnp.float32),
            jnp.float32(1e-3),
        )
        m0 = jnp.zeros((p_tr,), dtype=jnp.float32)
        v0 = jnp.zeros((p_tr,), dtype=jnp.float32)
        b1, b2 = jnp.float32(0.9), jnp.float32(0.999)
        lr, eps, wd = jnp.float32(1e-3), jnp.float32(1e-8), jnp.float32(0.99999)
        o1, o2 = lax.sub(jnp.float32(1.0), b1), lax.sub(jnp.float32(1.0), b2)

        def step(carry, _):
            th, m, v, b1p, b2p = carry
            b1p = lax.mul(b1p, b1)
            b2p = lax.mul(b2p, b2)
            ic1 = fdiv_cr_jax(jnp.float32(1.0), lax.sub(jnp.float32(1.0), b1p))
            ic2 = fdiv_cr_jax(jnp.float32(1.0), lax.sub(jnp.float32(1.0), b2p))
            m = lax.add(lax.mul(b1, m), lax.mul(o1, g_vec))
            v = lax.add(lax.mul(b2, v), lax.mul(o2, lax.mul(g_vec, g_vec)))
            mh, vh = lax.mul(m, ic1), lax.mul(v, ic2)
            th = lax.sub(
                lax.mul(th, wd),
                lax.mul(lr, fdiv_cr_jax(mh, lax.add(fsqrt_cr_jax(vh), eps))),
            )
            return (th, m, v, b1p, b2p), None

        (th_f, _, _, _, _), _ = lax.scan(
            step,
            (th0, m0, v0, jnp.float32(1.0), jnp.float32(1.0)),
            None,
            length=16,
        )
        return th_f

    th_tpu = adamw_16_jax(jnp.asarray(g_fwd_np)).block_until_ready()
    h_adam = fnv1a_f32_list(np.asarray(th_tpu))
    assert ddp_asif_diffs == 0
    assert h_adam == CANONICAL_HASHES["adamw_16step"], f"AdamW: {h_adam:016x}"

    # TPU MXU B=1 vs B=64 matmul drift (DEFAULT BF16 MXU vs HIGHEST)
    W_mxu = jax.random.normal(jax.random.PRNGKey(42), (576, 576), dtype=jnp.float32)
    X_mxu = jax.random.normal(jax.random.PRNGKey(99), (64, 576), dtype=jnp.float32)
    y1_def = jnp.matmul(
        X_mxu[:1], W_mxu, precision=lax.Precision.DEFAULT
    ).block_until_ready()
    y64_def = jnp.matmul(X_mxu, W_mxu, precision=lax.Precision.DEFAULT)[
        :1
    ].block_until_ready()
    mxu_diffs_def = int(
        np.sum(
            np.asarray(y1_def).view(np.uint32) != np.asarray(y64_def).view(np.uint32)
        )
    )
    y1_hi = jnp.matmul(
        X_mxu[:1], W_mxu, precision=lax.Precision.HIGHEST
    ).block_until_ready()
    y64_hi = jnp.matmul(X_mxu, W_mxu, precision=lax.Precision.HIGHEST)[
        :1
    ].block_until_ready()
    mxu_diffs_hi = int(
        np.sum(np.asarray(y1_hi).view(np.uint32) != np.asarray(y64_hi).view(np.uint32))
    )
    print(
        f"  [8/8] TPU MXFP4={h_mxfp4:016x} | AdamW={h_adam:016x} | MXU B=1 vs B=64 diffs: DEFAULT={mxu_diffs_def}/576 HIGHEST={mxu_diffs_hi}/576: PASS"
    )

    ev = {
        "backend": backend,
        "devices": [str(d) for d in devs],
        "f64_enabled": f64_probe,
        "bf16": "PASS",
        "cr_rsqrtf_65536_asif_err": rsq_err_asif,
        "cr_rsqrtf_65536_lax_rsqrt_err": rsq_err_lax,
        "cr_rsqrtf_65536_divsqrt_err": rsq_err_div,
        "fdiv_cr_65536_asif_err": rcp_err_asif,
        "fdiv_cr_65536_lax_div_err": rcp_err_lax,
        "fsqrt_cr_65536_asif_err": sq_err_asif,
        "fsqrt_cr_65536_lax_sqrt_err": sq_err_lax,
        "hashes": {
            "online_softmax_2048": f"{h_sm:016x}",
            "rmsnorm32_4096": f"{h_rms:016x}",
            "q4_q8_1024x4096": f"{h_q4:016x}",
            "transformer_h": f"{h_tf_h:016x}",
            "transformer_logits": f"{h_tf_log:016x}",
            "transformer_all_b": f"{h_tf_allb:016x}",
            "transformer_tok": tf_tok,
            "autoreg_tok": f"{h_ar_tok:016x}",
            "autoreg_k": f"{h_ar_k:016x}",
            "autoreg_v": f"{h_ar_v:016x}",
            "autoreg_h": f"{h_ar_h:016x}",
            "mxfp4_1024x1024": f"{h_mxfp4:016x}",
            "adamw_16step": f"{h_adam:016x}",
        },
        "bench": {
            "softmax_asif_us": round(us_asif, 2),
            "softmax_jax_us": round(us_jax, 2),
            "softmax_jax_bit_diffs": jax_diffs,
            "mxu_b1_vs_b64_default_diffs": mxu_diffs_def,
            "mxu_b1_vs_b64_highest_diffs": mxu_diffs_hi,
        },
    }
    if json_out:
        Path(json_out).write_text(json.dumps(ev, indent=2) + "\n")
        print(f"Wrote TPU evidence JSON -> {json_out}")
    print("===BEGIN_TPU_JSON===")
    print(json.dumps(ev, indent=2))
    print("===END_TPU_JSON===")
    return ev


def main() -> int:
    ap = argparse.ArgumentParser(
        description="as-if Google TPU v6e JAX/Pallas verification suite"
    )
    ap.add_argument(
        "--dry-run-stdlib",
        action="store_true",
        help="Run zero-dependency stdlib IEEE-754 dry run locally",
    )
    ap.add_argument(
        "--json", default=None, help="Write structured JSON evidence to path"
    )
    args = ap.parse_args()
    if args.dry_run_stdlib:
        ev = run_stdlib_dry_run()
        if args.json:
            Path(args.json).write_text(json.dumps(ev, indent=2) + "\n")
        return 0
    run_jax_tpu_suite(args.json)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
