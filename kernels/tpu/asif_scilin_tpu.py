#!/usr/bin/env python3
"""Fixed scientific workload for JAX and a portable integer control.

The stdlib path checks only FFT, power, Cholesky, solve and GEMM.
The JAX path also checks dense causal attention forward and backward.
Arithmetic, backend and input coverage are documented in
docs/training-audit.md and docs/jax-audit.md.
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import math
import platform
import struct
import sys
from pathlib import Path

CANONICAL_SCILIN = {
    "fft1024": 0x9A7E4A9599C2C58B,
    "psd1024": 0x41ECC280F94971DA,
    "chol64_L": 0x7D15F28BA39B9AF0,
    "chol64_x": 0xA27A13681F12B11A,
    "attention64_O": 0x29CB088C9E6B01DD,
    "attention64_dQ": 0x2BFBAE3DC3FDCE95,
    "attention64_dK": 0x4D896D1FEB443144,
    "attention64_dV": 0x71076B5FC4729A8F,
    "gemm64_C": 0x459C026C48754881,
}

EXP2_HI = [
    0x3F800000,
    0x3F8164D2,
    0x3F82CD87,
    0x3F843A29,
    0x3F85AAC3,
    0x3F871F62,
    0x3F88980F,
    0x3F8A14D5,
    0x3F8B95C2,
    0x3F8D1ADF,
    0x3F8EA43A,
    0x3F9031DC,
    0x3F91C3D3,
    0x3F935A2B,
    0x3F94F4F0,
    0x3F96942D,
    0x3F9837F0,
    0x3F99E046,
    0x3F9B8D3A,
    0x3F9D3EDA,
    0x3F9EF532,
    0x3FA0B051,
    0x3FA27043,
    0x3FA43516,
    0x3FA5FED7,
    0x3FA7CD94,
    0x3FA9A15B,
    0x3FAB7A3A,
    0x3FAD583F,
    0x3FAF3B79,
    0x3FB123F6,
    0x3FB311C4,
    0x3FB504F3,
    0x3FB6FD92,
    0x3FB8FBAF,
    0x3FBAFF5B,
    0x3FBD08A4,
    0x3FBF179A,
    0x3FC12C4D,
    0x3FC346CD,
    0x3FC5672A,
    0x3FC78D75,
    0x3FC9B9BE,
    0x3FCBEC15,
    0x3FCE248C,
    0x3FD06334,
    0x3FD2A81E,
    0x3FD4F35B,
    0x3FD744FD,
    0x3FD99D16,
    0x3FDBFBB8,
    0x3FDE60F5,
    0x3FE0CCDF,
    0x3FE33F89,
    0x3FE5B907,
    0x3FE8396A,
    0x3FEAC0C7,
    0x3FED4F30,
    0x3FEFE4BA,
    0x3FF28177,
    0x3FF5257D,
    0x3FF7D0DF,
    0x3FFA83B3,
    0x3FFD3E0C,
]
EXP2_LO = [
    0x00000000,
    0xB1C43FD0,
    0xB34EA7A9,
    0xB2F14C87,
    0x334F9891,
    0xB352C2E6,
    0xB37EDA4B,
    0x336A92DE,
    0xB260ABA1,
    0x3336FCB7,
    0xB3697465,
    0x330628CD,
    0x33675624,
    0x32BC4F9C,
    0xB32E0212,
    0x32DC8061,
    0x33231B71,
    0xB359BE90,
    0xB30C5563,
    0xB331A601,
    0x33412342,
    0x31FB9715,
    0x30C3125A,
    0xB323EC33,
    0xB32C9D5E,
    0xB3162D36,
    0xB3162B08,
    0xB314AD82,
    0xB22DEAF6,
    0xB3252DEB,
    0xB37C5AA8,
    0x32154889,
    0x32CFE77A,
    0xB266B974,
    0x330EC5F7,
    0xB31BD983,
    0xB3414FE8,
    0xB3130B1A,
    0xB2D6663E,
    0xB2976DA2,
    0x320AA837,
    0xB2DD5119,
    0xB37323A2,
    0xB006C6C2,
    0x3228FC24,
    0xB2944353,
    0xB35C1DAA,
    0xB3286024,
    0xB2D4A58A,
    0xB2F61D41,
    0xB3504A1C,
    0xB37B43E3,
    0xB21EAB59,
    0x33657D15,
    0xB2441BE6,
    0x33207898,
    0xB24116DE,
    0x3276CCA1,
    0xB348464A,
    0x32F167FF,
    0x32292436,
    0x336615A2,
    0xB2923758,
    0x31CF486C,
]
HARD_EXP2 = [
    (0x33B8AA3B, 0x3F800001),
    (0x37E338EB, 0x3F80009D),
    (0x383ECB1D, 0x3F800109),
    (0x3A0B4316, 0x3F800C11),
    (0x3B429D37, 0x3F804385),
    (0x3B53AA14, 0x3F804971),
    (0x3C02A9AD, 0x3F80B5A3),
    (0x3DC9ABE2, 0x3F890AB5),
    (0xB338AA3C, 0x3F7FFFFF),
    (0xB4FDEA14, 0x3F7FFFFB),
    (0xB5160A52, 0x3F7FFFF9),
    (0xB63B8CF0, 0x3F7FFFDF),
    (0xB8D3D026, 0x3F7FFB69),
    (0xBCF3A937, 0x3F7AC6B1),
]
SIN64_HI = [
    0x00000000,
    0x3D48FB30,
    0x3DC8BD36,
    0x3E164083,
    0x3E47C5C2,
    0x3E78CFCC,
    0x3E94A031,
    0x3EAC7CD4,
    0x3EC3EF15,
    0x3EDAE880,
    0x3EF15AEA,
    0x3F039C3D,
    0x3F0E39DA,
    0x3F187FC0,
    0x3F226799,
    0x3F2BEB4A,
    0x3F3504F3,
    0x3F3DAEF9,
    0x3F45E403,
    0x3F4D9F02,
    0x3F54DB31,
    0x3F5B941A,
    0x3F61C598,
    0x3F676BD8,
    0x3F6C835E,
    0x3F710908,
    0x3F74FA0B,
    0x3F7853F8,
    0x3F7B14BE,
    0x3F7D3AAC,
    0x3F7EC46D,
    0x3F7FB10F,
    0x3F800000,
]
SIN64_LO = [
    0x00000000,
    0xB0EF227F,
    0xB07592F5,
    0x31E8E614,
    0xB0E5967D,
    0xB11BD41D,
    0x326D59F0,
    0xB2254E02,
    0x31D5D52C,
    0x321E15CC,
    0xB1FF2139,
    0xB25BA002,
    0xB24A32E7,
    0xB1C7A3F3,
    0x322123BB,
    0xB2B73136,
    0x324FE77A,
    0x319AABEC,
    0x32B15174,
    0x327E70E8,
    0x3290EA1A,
    0x32232DC8,
    0xB2E7F425,
    0xB2BC3389,
    0x32F328D4,
    0x321ED0DD,
    0xB2939D22,
    0xB20DB9E5,
    0x32FF75CB,
    0xB0F75AE9,
    0x31F44949,
    0x31DE5B5F,
    0x80000000,
]
COS64_HI = [
    0x3F800000,
    0x3F7FB10F,
    0x3F7EC46D,
    0x3F7D3AAC,
    0x3F7B14BE,
    0x3F7853F8,
    0x3F74FA0B,
    0x3F710908,
    0x3F6C835E,
    0x3F676BD8,
    0x3F61C598,
    0x3F5B941A,
    0x3F54DB31,
    0x3F4D9F02,
    0x3F45E403,
    0x3F3DAEF9,
    0x3F3504F3,
    0x3F2BEB4A,
    0x3F226799,
    0x3F187FC0,
    0x3F0E39DA,
    0x3F039C3D,
    0x3EF15AEA,
    0x3EDAE880,
    0x3EC3EF15,
    0x3EAC7CD4,
    0x3E94A031,
    0x3E78CFCC,
    0x3E47C5C2,
    0x3E164083,
    0x3DC8BD36,
    0x3D48FB30,
    0x80000000,
]
COS64_LO = [
    0x00000000,
    0x31DE5B5F,
    0x31F44949,
    0xB0F75AE9,
    0x32FF75CB,
    0xB20DB9E5,
    0xB2939D22,
    0x321ED0DD,
    0x32F328D4,
    0xB2BC3389,
    0xB2E7F425,
    0x32232DC8,
    0x3290EA1A,
    0x327E70E8,
    0x32B15174,
    0x319AABEC,
    0x324FE77A,
    0xB2B73136,
    0x322123BB,
    0xB1C7A3F3,
    0xB24A32E7,
    0xB25BA002,
    0xB1FF2139,
    0x321E15CC,
    0x31D5D52C,
    0xB2254E02,
    0x326D59F0,
    0xB11BD41D,
    0xB0E5967D,
    0x31E8E614,
    0xB07592F5,
    0xB0EF227F,
    0x80000000,
]
HARD_SINPI = [
    (0x364D79E0, 0x3721616B),
    (0x375D7857, 0x382DF133),
    (0x386ACAF6, 0x393867E5),
    (0x3CC90961, 0x3D9DBCC9),
    (0x3D273E15, 0x3E02FDF7),
    (0x3D80C8A4, 0x3E48FAD5),
]
HARD_COSPI = [
    (0x390D23E4, 0x3F7FFFFF),
    (0x398721A7, 0x3F7FFFFB),
    (0x3EDFCDD7, 0x3E48FAD5),
]


def f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def f2u(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def u2f(u: int) -> float:
    return struct.unpack("<f", struct.pack("<I", u & 0xFFFFFFFF))[0]


def fnv_f32_seq(vals) -> int:
    h = 14695981039346656037
    mask = 0xFFFFFFFFFFFFFFFF
    for v in vals:
        h ^= f2u(float(v))
        h = (h * 1099511628211) & mask
    return h


def lcg_gen(seed: int, count: int) -> list[float]:
    st = seed & 0xFFFFFFFF
    inv = f32(1.0 / 8388608.0)
    out = [0.0] * count
    for i in range(count):
        st = (st * 1664525 + 1013904223) & 0xFFFFFFFF
        raw = st >> 8
        out[i] = f32(f32(float(raw) * inv) - 1.0)
    return out


# =============================================================================
# 1. Standard library check of five digests. Attention requires JAX.
# =============================================================================
def run_stdlib_dry_run() -> dict:
    lib = ctypes.CDLL("libm.so.6" if sys.platform.startswith("linux") else None)
    lib.fmaf.argtypes = [ctypes.c_float, ctypes.c_float, ctypes.c_float]
    lib.fmaf.restype = ctypes.c_float
    fmaf = lib.fmaf

    def dot2_py(a: list[float], b: list[float]) -> float:
        s = 0.0
        c = 0.0
        for ai, bi in zip(a, b):
            p = f32(ai * bi)
            e = f32(fmaf(ai, bi, -p))
            t = f32(s + p)
            v = f32(t - s)
            q = f32(f32(s - f32(t - v)) + f32(p - v))
            s = t
            c = f32(c + f32(q + e))
        return f32(s + c)

    # 1. FFT-1024 + PowerSpec
    n = 1024
    raw = lcg_gen(0x1024F00D, 2 * n)
    re = raw[0::2]
    im = raw[1::2]
    for i in range(n):
        j = int(f"{i:010b}"[::-1], 2)
        if j > i:
            re[i], re[j] = re[j], re[i]
            im[i], im[j] = im[j], im[i]
    length = 2
    while length <= n:
        half = length >> 1
        inv_half = f32(1.0 / float(half))
        for i in range(0, n, length):
            for k in range(half):
                ang = f32(-f32(float(k) * inv_half))
                wr = f32(math.cos(math.pi * ang))
                wi = f32(math.sin(math.pi * ang))
                u = i + k
                v = u + half
                ur, ui = re[u], im[u]
                vr, vi = re[v], im[v]
                tr = f32(f32(vr * wr) - f32(vi * wi))
                ti = f32(f32(vr * wi) + f32(vi * wr))
                re[u] = f32(ur + tr)
                im[u] = f32(ui + ti)
                re[v] = f32(ur - tr)
                im[v] = f32(ui - ti)
        length <<= 1
    psd = [f32(f32(re[i] * re[i]) + f32(im[i] * im[i])) for i in range(n)]
    h_fft = fnv_f32_seq(re) ^ (
        (fnv_f32_seq(im) * 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    )
    h_psd = fnv_f32_seq(psd)
    if h_fft != CANONICAL_SCILIN["fft1024"]:
        raise ValueError(f"fft mismatch: {h_fft:016x}")
    if h_psd != CANONICAL_SCILIN["psd1024"]:
        raise ValueError(f"psd mismatch: {h_psd:016x}")

    # 2. Cholesky-64 + TRSM
    n64, r8 = 64, 8
    raw2 = lcg_gen(0xC01E5640, n64 * (1 + r8))
    b_vec = [0.0] * n64
    u_mat = [[0.0] * r8 for _ in range(n64)]
    pos = 0
    for i in range(n64):
        b_vec[i] = raw2[pos]
        pos += 1
        for k in range(r8):
            u_mat[i][k] = f32(raw2[pos] * 0.5)
            pos += 1
    a_mat = [[0.0] * n64 for _ in range(n64)]
    l_mat = [[0.0] * n64 for _ in range(n64)]
    for i in range(n64):
        for j in range(n64):
            s = f32(dot2_py(u_mat[i], u_mat[j]) * 0.25)
            if i == j:
                s = f32(s + 8.0)
            a_mat[i][j] = s
    invd = [0.0] * n64
    for j in range(n64):
        diag = f32(a_mat[j][j] - dot2_py(l_mat[j][:j], l_mat[j][:j]))
        r = f32(1.0 / math.sqrt(diag))
        invd[j] = r
        l_mat[j][j] = f32(diag * r)
        for i in range(j + 1, n64):
            l_mat[i][j] = f32(
                f32(a_mat[i][j] - dot2_py(l_mat[i][:j], l_mat[j][:j])) * r
            )
    y_vec = [0.0] * n64
    for i in range(n64):
        y_vec[i] = f32(f32(b_vec[i] - dot2_py(l_mat[i][:i], y_vec[:i])) * invd[i])
    x_vec = [0.0] * n64
    for i in range(n64 - 1, -1, -1):
        col = [l_mat[j][i] for j in range(i + 1, n64)]
        x_vec[i] = f32(f32(y_vec[i] - dot2_py(col, x_vec[i + 1 :])) * invd[i])
    h_l = fnv_f32_seq([v for row in l_mat for v in row])
    h_x = fnv_f32_seq(x_vec)
    if h_l != CANONICAL_SCILIN["chol64_L"]:
        raise ValueError(f"chol_L mismatch: {h_l:016x}")
    if h_x != CANONICAL_SCILIN["chol64_x"]:
        raise ValueError(f"chol_x mismatch: {h_x:016x}")

    # 3. Dot2 GEMM-64
    raw4 = lcg_gen(0xD0726E33, 2 * n64 * n64)
    a4 = [[raw4[2 * (i * n64 + j)] for j in range(n64)] for i in range(n64)]
    b4 = [[raw4[2 * (i * n64 + j) + 1] for j in range(n64)] for i in range(n64)]
    c4 = [
        dot2_py(a4[i], [b4[k][j] for k in range(n64)])
        for i in range(n64)
        for j in range(n64)
    ]
    h_c = fnv_f32_seq(c4)
    if h_c != CANONICAL_SCILIN["gemm64_C"]:
        raise ValueError(f"gemm_C mismatch: {h_c:016x}")

    print(
        f"[stdlib, excluding attention] FFT={h_fft:016x} PSD={h_psd:016x} "
        f"Chol_L={h_l:016x} Chol_x={h_x:016x} GEMM_C={h_c:016x}"
    )
    return {
        "backend": "stdlib_dry_run",
        "platform": platform.platform(),
        "fft1024": f"{h_fft:016x}",
        "psd1024": f"{h_psd:016x}",
        "chol64_L": f"{h_l:016x}",
        "chol64_x": f"{h_x:016x}",
        "gemm64_C": f"{h_c:016x}",
    }


# =============================================================================
# 2. JAX arithmetic and fixed scientific workloads
# =============================================================================
def jax_primitives(*, integer=True):
    """Expose the same operations to the word tests and the scientific workload."""
    from types import SimpleNamespace

    import jax.numpy as jnp  # ty: ignore[import-not-found]
    from jax import lax  # ty: ignore[import-not-found]

    if __package__:
        from . import binary32_jax as words
    else:
        import binary32_jax as words

    def u2f_j(u):
        return lax.bitcast_convert_type(jnp.asarray(u, dtype=jnp.uint32), jnp.float32)

    def f2u_j(x):
        return lax.bitcast_convert_type(x.astype(jnp.float32), jnp.uint32)

    def smul(a, b):
        return lax.optimization_barrier(lax.mul(a, b))

    def sadd(a, b):
        return lax.optimization_barrier(lax.add(a, b))

    def ssub(a, b):
        return lax.optimization_barrier(lax.sub(a, b))

    # Split arithmetic for bounded reduced arguments. A barrier is not
    # a general IEEE guarantee. See the subnormal and overflow witnesses.
    def twoprod_f32(a, b):
        p = smul(a, b)
        c = jnp.float32(4097.0)
        ca = smul(c, a)
        ah = ssub(ca, ssub(ca, a))
        al = ssub(a, ah)
        cb = smul(c, b)
        bh = ssub(cb, ssub(cb, b))
        bl = ssub(b, bh)
        e = sadd(
            sadd(
                sadd(ssub(smul(ah, bh), p), smul(ah, bl)),
                smul(al, bh),
            ),
            smul(al, bl),
        )
        return p, e

    def twosum_f32(a, b):
        s = sadd(a, b)
        v = ssub(s, a)
        e = sadd(ssub(a, ssub(s, v)), ssub(b, v))
        return s, e

    def fast2sum_f32(a, b):
        s = sadd(a, b)
        e = ssub(b, ssub(s, a))
        return s, e

    def fma_f32(a, b, c):
        p_hi, p_lo = twoprod_f32(a, b)
        s_hi, s_lo = twosum_f32(p_hi, c)
        t_hi, t_lo = twosum_f32(s_lo, p_lo)
        tu = f2u_j(t_hi)
        even = (tu & jnp.uint32(1)) == 0
        nz = (t_lo != jnp.float32(0.0)) & (t_hi != jnp.float32(0.0)) & even
        same_sign = (t_lo > jnp.float32(0.0)) == (t_hi > jnp.float32(0.0))
        tu_odd = jnp.where(
            nz,
            jnp.where(same_sign, tu + jnp.uint32(1), tu - jnp.uint32(1)),
            tu,
        )
        return lax.add(s_hi, u2f_j(tu_odd))

    def df_add(ah, al, bh, bl):
        sh, sl = twosum_f32(ah, bh)
        th, tl = twosum_f32(al, bl)
        sl = lax.add(sl, th)
        sh, sl = fast2sum_f32(sh, sl)
        sl = lax.add(sl, tl)
        return fast2sum_f32(sh, sl)

    def df_add_f(ah, al, b):
        sh, sl = twosum_f32(ah, b)
        sl = lax.add(sl, al)
        return fast2sum_f32(sh, sl)

    def df_mul(ah, al, bh, bl):
        ph, pl = twoprod_f32(ah, bh)
        pl = fma_f32(ah, bl, fma_f32(al, bh, pl))
        return fast2sum_f32(ph, pl)

    def df_mul_f(ah, al, b):
        ph, pl = twoprod_f32(ah, b)
        pl = fma_f32(al, b, pl)
        return fast2sum_f32(ph, pl)

    exp2_hi_tbl = u2f_j(jnp.array(EXP2_HI, dtype=jnp.uint32))
    exp2_lo_tbl = u2f_j(jnp.array(EXP2_LO, dtype=jnp.uint32))
    sin64_hi_tbl = u2f_j(jnp.array(SIN64_HI, dtype=jnp.uint32))
    sin64_lo_tbl = u2f_j(jnp.array(SIN64_LO, dtype=jnp.uint32))
    cos64_hi_tbl = u2f_j(jnp.array(COS64_HI, dtype=jnp.uint32))
    cos64_lo_tbl = u2f_j(jnp.array(COS64_LO, dtype=jnp.uint32))

    def exp2f_cr_jax(x):
        ux = f2u_j(x)
        ax = ux & jnp.uint32(0x7FFFFFFF)
        # Range-reduce only safe operands. Handle the external limits
        # using input words, avoiding an out-of-range conversion to int.
        negative = ux >= jnp.uint32(0x80000000)
        high = ~negative & (ax >= jnp.uint32(0x43000000))
        low = negative & (ax >= jnp.uint32(0x43160000))
        tiny = ax < jnp.uint32(0x33000000)
        x = jnp.where(high | low | tiny, jnp.float32(0), x)
        kf = jnp.rint(lax.mul(x, jnp.float32(64.0)))
        ki = kf.astype(jnp.int32)
        r = fma_f32(kf, jnp.float32(-0.015625), x)
        j = ki & jnp.int32(63)
        k = (ki - j) >> jnp.int32(6)
        th = exp2_hi_tbl[j]
        tl = exp2_lo_tbl[j]
        p_tail = fma_f32(r, u2f_j(0x39218489), u2f_j(0x3AAEC3FF))
        p_tail = fma_f32(r, p_tail, u2f_j(0x3C1D955B))
        ph, pl = df_add_f(u2f_j(0x3D635847), u2f_j(0xB08FB5F4), lax.mul(r, p_tail))
        ph, pl = df_add(u2f_j(0x3E75FDF0), u2f_j(0xAF7A74E3), *df_mul_f(ph, pl, r))
        ph, pl = df_add(u2f_j(0x3F317218), u2f_j(0xB102E308), *df_mul_f(ph, pl, r))
        ph, pl = df_mul_f(ph, pl, r)
        vh, vl = df_add(th, tl, *df_mul(th, tl, ph, pl))
        vh, vl = fast2sum_f32(vh, vl)
        bits = words.scale_pair(f2u_j(vh), f2u_j(vl), k)
        bits = jnp.where(tiny, jnp.uint32(words.ONE), bits)
        bits = jnp.where(high, jnp.uint32(words.INF), bits)
        bits = jnp.where(low, jnp.uint32(0), bits)
        bits = jnp.where(ax > words.INF, jnp.uint32(words.NAN), bits)
        for hx, hy in HARD_EXP2:
            bits = jnp.where(ux == jnp.uint32(hx), jnp.uint32(hy), bits)
        return u2f_j(bits)

    def sincos_reduced_jax(rh, rl):
        jf = jnp.rint(lax.mul(rh, u2f_j(0x41A2F983)))
        ji = jf.astype(jnp.int32)
        neg_j = ji < jnp.int32(0)
        j = jnp.minimum(jnp.abs(ji), jnp.int32(32))
        jh, jl = df_mul_f(u2f_j(0x3D490FDB), u2f_j(0xB0BBBD2E), -jf)
        dh, dl = df_add(rh, rl, jh, jl)
        d2h, d2l = df_mul(dh, dl, dh, dl)
        sph, spl = df_add_f(
            u2f_j(0x3C088889), u2f_j(0xAFEEEEEF), lax.mul(d2h, u2f_j(0xB9500D01))
        )
        sph, spl = df_add(
            u2f_j(0xBE2AAAAB), u2f_j(0x31AAAAAB), *df_mul(sph, spl, d2h, d2l)
        )
        d3h, d3l = df_mul(dh, dl, d2h, d2l)
        sdh, sdl = df_add(dh, dl, *df_mul(d3h, d3l, sph, spl))
        cph, cpl = df_add_f(
            u2f_j(0x3D2AAAAB), u2f_j(0xB0AAAAAB), lax.mul(d2h, u2f_j(0xBAB60B61))
        )
        cph, cpl = df_add(
            u2f_j(0xBF000000), jnp.float32(0.0), *df_mul(cph, cpl, d2h, d2l)
        )
        cdh, cdl = df_add(
            jnp.float32(1.0), jnp.float32(0.0), *df_mul(d2h, d2l, cph, cpl)
        )
        sjh = jnp.where(neg_j, -sin64_hi_tbl[j], sin64_hi_tbl[j])
        sjl = jnp.where(neg_j, -sin64_lo_tbl[j], sin64_lo_tbl[j])
        cjh = cos64_hi_tbl[j]
        cjl = cos64_lo_tbl[j]
        osh, osl = df_add(*df_mul(sjh, sjl, cdh, cdl), *df_mul(cjh, cjl, sdh, sdl))
        och, ocl = df_add(*df_mul(cjh, cjl, cdh, cdl), *df_mul(-sjh, -sjl, sdh, sdl))
        return osh, osl, och, ocl

    def sincospi_cr_jax(x):
        ux = f2u_j(x)
        sign = ux & jnp.uint32(0x80000000)
        ax = ux & jnp.uint32(0x7FFFFFFF)
        tiny = ax < jnp.uint32(words.SINPI_LIMIT)
        integral = ax >= jnp.uint32(0x4B000000)
        a = u2f_j(jnp.where(tiny | integral, jnp.uint32(0), ax))
        kf = jnp.rint(lax.mul(a, jnp.float32(2.0)))
        q = kf.astype(jnp.int32) & jnp.int32(3)
        t = lax.sub(a, lax.mul(jnp.float32(0.5), kf))
        rh_c, rl_c = df_mul_f(u2f_j(0x40490FDB), u2f_j(0xB3BBBD2E), t)
        rh_s, rl_s = df_add_f(rh_c, rl_c, lax.mul(t, u2f_j(0xA7772CED)))
        svh_s, svl_s, cvh_s, cvl_s = sincos_reduced_jax(rh_s, rl_s)
        svh_c, svl_c, cvh_c, cvl_c = sincos_reduced_jax(rh_c, rl_c)
        # sinpi(x)
        sv_raw = jnp.where(
            (q & jnp.int32(1)) != 0, lax.add(cvh_s, cvl_s), lax.add(svh_s, svl_s)
        )
        sv_raw = jnp.where((q & jnp.int32(2)) != 0, -sv_raw, sv_raw)
        sv_exact = jnp.where(
            (q & jnp.int32(1)) == 0,
            u2f_j(sign),
            u2f_j(
                sign
                ^ jnp.where(
                    (q & jnp.int32(2)) != 0, jnp.uint32(0x80000000), jnp.uint32(0)
                )
                ^ jnp.uint32(0x3F800000)
            ),
        )
        sin_out = jnp.where(
            t == jnp.float32(0.0), sv_exact, u2f_j(f2u_j(sv_raw) ^ sign)
        )
        sin_out = u2f_j(jnp.where(tiny, sign | words.tiny_sinpi(ax), f2u_j(sin_out)))
        for hx, hy in HARD_SINPI:
            sin_out = jnp.where(
                ax == jnp.uint32(hx), u2f_j(sign | jnp.uint32(hy)), sin_out
            )
        # cospi(x)
        cv_raw = jnp.where(
            q == 0,
            lax.add(cvh_c, cvl_c),
            jnp.where(
                q == 1,
                -lax.add(svh_c, svl_c),
                jnp.where(q == 2, -lax.add(cvh_c, cvl_c), lax.add(svh_c, svl_c)),
            ),
        )
        cv_exact = jnp.where(
            (q & jnp.int32(1)) != 0,
            jnp.float32(0.0),
            jnp.where((q & jnp.int32(2)) != 0, jnp.float32(-1.0), jnp.float32(1.0)),
        )
        cos_out = jnp.where(t == jnp.float32(0.0), cv_exact, cv_raw)
        cos_out = jnp.where(ax < jnp.uint32(0x38800000), jnp.float32(1.0), cos_out)
        for hx, hy in HARD_COSPI:
            cos_out = jnp.where(ax == jnp.uint32(hx), u2f_j(hy), cos_out)
        # From 2^23 through 2^24 the low bit is integer parity.
        # Thereafter every finite value is an even integer.
        odd = (ax < jnp.uint32(0x4B800000)) & ((ax & jnp.uint32(1)) != 0)
        integer_cos = jnp.where(odd, jnp.float32(-1), jnp.float32(1))
        cos_out = jnp.where(integral, integer_cos, cos_out)
        nan = jnp.uint32(words.NAN)
        return (
            u2f_j(jnp.where(ax >= words.INF, nan, f2u_j(cos_out))),
            u2f_j(jnp.where(ax >= words.INF, nan, f2u_j(sin_out))),
        )

    def as_float(fn):
        def operation(*args):
            return u2f_j(fn(*(f2u_j(a) for a in args)))

        return operation

    def integer_product(a, b):
        x, y = f2u_j(a), f2u_j(b)
        p = words.mul(x, y)
        return u2f_j(p), u2f_j(words.fma(x, y, p ^ jnp.uint32(words.SIGN)))

    def integer_sum(a, b):
        x, y = f2u_j(a), f2u_j(b)
        s = words.add(x, y)
        first = (x & jnp.uint32(words.MASK)) >= (y & jnp.uint32(words.MASK))
        hi, lo = jnp.where(first, x, y), jnp.where(first, y, x)
        r = words.sub(lo, words.sub(s, hi))
        # The six-operation control returns +0 on an exact finite sum.
        return u2f_j(s), u2f_j(jnp.where(r == jnp.uint32(words.SIGN), jnp.uint32(0), r))

    return SimpleNamespace(
        u2f=u2f_j,
        add=as_float(words.add) if integer else sadd,
        sub=as_float(words.sub) if integer else ssub,
        mul=as_float(words.mul) if integer else smul,
        two_sum=integer_sum if integer else twosum_f32,
        two_prod=integer_product if integer else twoprod_f32,
        fma=as_float(words.fma) if integer else fma_f32,
        divide=as_float(words.divide),
        rsqrt=as_float(words.rsqrt),
        exp2=exp2f_cr_jax,
        sincospi=sincospi_cr_jax,
    )


def compare_words(path: Path, planes: dict) -> dict:
    """Stream order is fixed by tests/training/reference.cpp."""
    import numpy as np  # ty: ignore[import-not-found]

    data = path.read_bytes()
    if len(data) != 52352 * 4:
        raise ValueError(f"expected 52352 binary32 words, got {len(data)} bytes")
    expected = np.frombuffer(data, dtype="<u4")
    pos = 0
    for name, plane in planes.items():
        values = np.asarray(plane)
        if values.dtype != np.float32:
            raise ValueError(f"{name} has dtype {values.dtype}")
        words = values.ravel().view(np.uint32)
        want = expected[pos : pos + words.size]
        bad = np.flatnonzero(words != want)
        if len(bad):
            i = bad[0]
            raise ValueError(
                f"{name}[{i}] got {words[i]:08x} expected {want[i]:08x}, {len(bad)} mismatches"
            )
        pos += words.size
    if pos != expected.size:
        raise ValueError(f"checked {pos} words, expected {expected.size}")
    return {"words": pos, "sha256": hashlib.sha256(data).hexdigest()}


def run_jax_tpu_scilin(json_out: str | None, *, integer=False, reference=None) -> dict:
    import jax  # ty: ignore[import-not-found]
    import jax.numpy as jnp  # ty: ignore[import-not-found]
    import numpy as np  # ty: ignore[import-not-found]
    from jax import lax  # ty: ignore[import-not-found]

    jax.config.update("jax_default_matmul_precision", "highest")
    devs = jax.devices()
    backend = jax.default_backend()
    print(f"Scientific workload on backend={backend}, devices={[str(d) for d in devs]}")

    ops = jax_primitives(integer=integer)
    u2f_j, sadd, ssub, smul = ops.u2f, ops.add, ops.sub, ops.mul
    twoprod_f32, twosum_f32 = ops.two_prod, ops.two_sum
    fdiv_cr_jax, cr_rsqrtf_jax = ops.divide, ops.rsqrt
    exp2f_cr_jax, sincospi_cr_jax = ops.exp2, ops.sincospi

    def dot2_axis0(a, b, active_mask=None):
        """Canonical sequential Ogita-Rump-Oishi Dot2 along axis 0 (vectorized over trailing dims)."""
        zero = jnp.zeros(a.shape[1:], dtype=jnp.float32)

        def step(carry, idx):
            s, c = carry
            ai = a[idx]
            bi = b[idx]
            p, e = twoprod_f32(ai, bi)
            t, q = twosum_f32(s, p)
            s_new = t
            c_new = sadd(c, sadd(q, e))
            if active_mask is not None:
                m = active_mask[idx]
                s_new = jnp.where(m, s_new, s)
                c_new = jnp.where(m, c_new, c)
            return (s_new, c_new), None

        (s_f, c_f), _ = lax.scan(step, (zero, zero), jnp.arange(a.shape[0]))
        return sadd(s_f, c_f)

    # ---------- 1. FFT-1024 + PowerSpec ----------
    @jax.jit
    def fft1024_jax(re0, im0):
        bitrev = jnp.array(
            [int(f"{i:010b}"[::-1], 2) for i in range(1024)], dtype=jnp.int32
        )
        re = re0[bitrev]
        im = im0[bitrev]
        for s in range(10):
            half = 1 << s
            length = half << 1
            nblk = 1024 // length
            re_v = re.reshape(nblk, 2, half)
            im_v = im.reshape(nblk, 2, half)
            ks = jnp.arange(half, dtype=jnp.float32)
            ang = -smul(ks, jnp.float32(1.0 / float(half)))
            wr, wi = sincospi_cr_jax(ang)
            wr = wr[None, :]
            wi = wi[None, :]
            ur, ui = re_v[:, 0, :], im_v[:, 0, :]
            vr, vi = re_v[:, 1, :], im_v[:, 1, :]
            tr = ssub(smul(vr, wr), smul(vi, wi))
            ti = sadd(smul(vr, wi), smul(vi, wr))
            re_new = jnp.stack([sadd(ur, tr), ssub(ur, tr)], axis=1).reshape(1024)
            im_new = jnp.stack([sadd(ui, ti), ssub(ui, ti)], axis=1).reshape(1024)
            re, im = re_new, im_new
        psd = sadd(smul(re, re), smul(im, im))
        return re, im, psd

    raw1 = lcg_gen(0x1024F00D, 2048)
    re0_j = jnp.array(raw1[0::2], dtype=jnp.float32)
    im0_j = jnp.array(raw1[1::2], dtype=jnp.float32)
    re_out, im_out, psd_out = fft1024_jax(re0_j, im0_j)
    re_out.block_until_ready()
    re_np, im_np, psd_np = np.asarray(re_out), np.asarray(im_out), np.asarray(psd_out)
    h_fft = fnv_f32_seq(re_np) ^ (
        (fnv_f32_seq(im_np) * 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    )
    h_psd = fnv_f32_seq(psd_np)
    # Naive JAX FFT drift
    z_naive = jnp.fft.fft(re0_j + 1j * im0_j)
    z_re = np.asarray(jnp.real(z_naive).astype(jnp.float32))
    z_im = np.asarray(jnp.imag(z_naive).astype(jnp.float32))
    psd_naive = np.asarray(
        (jnp.real(z_naive) ** 2 + jnp.imag(z_naive) ** 2).astype(jnp.float32)
    )
    fft_naive_diffs = int(
        np.sum(
            (z_re.view(np.uint32) != re_np.view(np.uint32))
            | (z_im.view(np.uint32) != im_np.view(np.uint32))
        )
    )
    psd_naive_diffs = int(np.sum(psd_naive.view(np.uint32) != psd_np.view(np.uint32)))

    # ---------- 2. Cholesky-64 + TRSM ----------
    @jax.jit
    def cholesky64_jax(u_mat, b_vec):
        # Build A = 0.25 * Dot2(U, U^T) + 8*I
        u_a = jnp.broadcast_to(u_mat.T[:, :, None], (8, 64, 64))
        u_b = jnp.broadcast_to(u_mat.T[:, None, :], (8, 64, 64))
        a_mat = smul(dot2_axis0(u_a, u_b), jnp.float32(0.25))
        a_mat = jnp.where(jnp.eye(64, dtype=bool), sadd(a_mat, jnp.float32(8.0)), a_mat)

        def chol_col(j, carry):
            l_cur, invd_cur = carry
            mask_j = jnp.arange(64) < j
            lj = l_cur[j, :]
            diag_sum = dot2_axis0(lj, lj, active_mask=mask_j)
            diag = ssub(a_mat[j, j], diag_sum)
            r = cr_rsqrtf_jax(diag)
            l_jj = smul(diag, r)
            # Vectorized dot(L[i, :j], L[j, :j]) for all i
            dots = dot2_axis0(
                l_cur.T,
                jnp.broadcast_to(lj[:, None], (64, 64)),
                active_mask=mask_j[:, None],
            )
            col_vals = smul(ssub(a_mat[:, j], dots), r)
            rows = jnp.arange(64)
            new_col = jnp.where(
                rows == j, l_jj, jnp.where(rows > j, col_vals, l_cur[:, j])
            )
            l_cur = l_cur.at[:, j].set(new_col)
            invd_cur = invd_cur.at[j].set(r)
            return (l_cur, invd_cur)

        l_mat, invd = lax.fori_loop(
            0,
            64,
            chol_col,
            (jnp.zeros((64, 64), jnp.float32), jnp.zeros(64, jnp.float32)),
        )

        def fwd_trsm(i, y_cur):
            mask_i = jnp.arange(64) < i
            d = dot2_axis0(l_mat[i, :], y_cur, active_mask=mask_i)
            yi = smul(ssub(b_vec[i], d), invd[i])
            return y_cur.at[i].set(yi)

        y_vec = lax.fori_loop(0, 64, fwd_trsm, jnp.zeros(64, jnp.float32))

        def bwd_trsm(step, x_cur):
            i = 63 - step
            mask_i = jnp.arange(64) > i
            d = dot2_axis0(l_mat[:, i], x_cur, active_mask=mask_i)
            xi = smul(ssub(y_vec[i], d), invd[i])
            return x_cur.at[i].set(xi)

        x_vec = lax.fori_loop(0, 64, bwd_trsm, jnp.zeros(64, jnp.float32))
        return a_mat, l_mat, x_vec

    raw2 = lcg_gen(0xC01E5640, 64 * 9)
    b2 = np.array([raw2[i * 9] for i in range(64)], dtype=np.float32)
    u2 = np.array(
        [[f32(raw2[i * 9 + 1 + k] * 0.5) for k in range(8)] for i in range(64)],
        dtype=np.float32,
    )
    a_j, l_j, x_j = cholesky64_jax(jnp.array(u2), jnp.array(b2))
    x_j.block_until_ready()
    l_np, x_np = np.asarray(l_j), np.asarray(x_j)
    h_l = fnv_f32_seq(l_np.ravel())
    h_x = fnv_f32_seq(x_np)
    l_naive = np.asarray(jnp.linalg.cholesky(a_j).astype(jnp.float32))
    x_naive = np.asarray(jnp.linalg.solve(a_j, jnp.array(b2)).astype(jnp.float32))
    chol_l_naive_diffs = int(np.sum(l_naive.view(np.uint32) != l_np.view(np.uint32)))
    chol_x_naive_diffs = int(np.sum(x_naive.view(np.uint32) != x_np.view(np.uint32)))

    # ---------- 3. Dense causal attention forward and backward (O, dQ, dK, dV) ----------
    @jax.jit
    def attention64_jax(q_m, k_m, v_m, do_m):
        scale = jnp.float32(0.125)
        scale_log2 = u2f_j(0x3E38AA3B)
        # S[i, j] = Dot2(Q[i], K[j]) * scale_log2
        s_mat = smul(
            dot2_axis0(
                jnp.broadcast_to(q_m.T[:, :, None], (64, 64, 64)),
                jnp.broadcast_to(k_m.T[:, None, :], (64, 64, 64)),
            ),
            scale_log2,
        )
        causal = jnp.tril(jnp.ones((64, 64), dtype=bool))
        mx = jnp.max(
            jnp.where(causal, s_mat, jnp.float32(-1e30)), axis=1, keepdims=True
        )
        e_mat = jnp.where(causal, exp2f_cr_jax(ssub(s_mat, mx)), jnp.float32(0.0))

        # Exact left-to-right lsum per row for j <= i
        def sum_row(carry, j):
            m = jnp.arange(64) >= j
            return jnp.where(m, sadd(carry, e_mat[:, j]), carry), None

        lsum, _ = lax.scan(sum_row, jnp.zeros(64, jnp.float32), jnp.arange(64))
        inv_l = fdiv_cr_jax(jnp.float32(1.0), lsum)[:, None]
        p_mat = jnp.where(causal, smul(e_mat, inv_l), jnp.float32(0.0))

        # O[i, k] = Dot2(P[i, :i+1], V[:i+1, k])
        o_mat = dot2_axis0(
            jnp.broadcast_to(p_mat.T[:, :, None], (64, 64, 64)),
            jnp.broadcast_to(v_m[:, None, :], (64, 64, 64)),
            active_mask=causal.T[:, :, None],
        )
        # Backward: D[i] = Dot2(dO[i], O[i]), dP[i, j] = Dot2(dO[i], V[j])
        d_vec = dot2_axis0(do_m.T, o_mat.T)
        dp_mat = dot2_axis0(
            jnp.broadcast_to(do_m.T[:, :, None], (64, 64, 64)),
            jnp.broadcast_to(v_m.T[:, None, :], (64, 64, 64)),
        )
        ds_mat = jnp.where(
            causal,
            smul(smul(p_mat, ssub(dp_mat, d_vec[:, None])), scale),
            jnp.float32(0.0),
        )
        dq_mat = dot2_axis0(
            jnp.broadcast_to(ds_mat.T[:, :, None], (64, 64, 64)),
            jnp.broadcast_to(k_m[:, None, :], (64, 64, 64)),
            active_mask=causal.T[:, :, None],
        )
        # dK[j, k] = Dot2_{i=j..63}(dS[i, j], Q[i, k]), dV[j, k] = Dot2_{i=j..63}(P[i, j], dO[i, k])
        dk_mat = dot2_axis0(
            jnp.broadcast_to(ds_mat[:, :, None], (64, 64, 64)),
            jnp.broadcast_to(q_m[:, None, :], (64, 64, 64)),
            active_mask=causal[:, :, None],
        )
        dv_mat = dot2_axis0(
            jnp.broadcast_to(p_mat[:, :, None], (64, 64, 64)),
            jnp.broadcast_to(do_m[:, None, :], (64, 64, 64)),
            active_mask=causal[:, :, None],
        )
        return o_mat, dq_mat, dk_mat, dv_mat, p_mat, ds_mat, d_vec

    raw3 = lcg_gen(0xF1A54B2D, 4 * 64 * 64)
    q3 = np.array([f32(v * 0.5) for v in raw3[0::4]], dtype=np.float32).reshape(64, 64)
    k3 = np.array([f32(v * 0.5) for v in raw3[1::4]], dtype=np.float32).reshape(64, 64)
    v3 = np.array([f32(v * 0.5) for v in raw3[2::4]], dtype=np.float32).reshape(64, 64)
    do3 = np.array([f32(v * 0.5) for v in raw3[3::4]], dtype=np.float32).reshape(64, 64)
    q3_j, k3_j, v3_j, do3_j = (
        jnp.array(q3),
        jnp.array(k3),
        jnp.array(v3),
        jnp.array(do3),
    )
    o_j, dq_j, dk_j, dv_j, p_j, ds_j, d_j = attention64_jax(q3_j, k3_j, v3_j, do3_j)
    dv_j.block_until_ready()
    o_np, dq_np, dk_np, dv_np = (
        np.asarray(o_j),
        np.asarray(dq_j),
        np.asarray(dk_j),
        np.asarray(dv_j),
    )
    h_o = fnv_f32_seq(o_np.ravel())
    h_dq = fnv_f32_seq(dq_np.ravel())
    h_dk = fnv_f32_seq(dk_np.ravel())
    h_dv = fnv_f32_seq(dv_np.ravel())
    # Naive JAX Attention drift
    causal_np = jnp.tril(jnp.ones((64, 64), dtype=bool))
    s_n = jnp.where(causal_np, (q3_j @ k3_j.T) * jnp.float32(0.125), jnp.float32(-1e30))
    p_n = jax.nn.softmax(s_n, axis=-1)
    o_n = np.asarray((p_n @ v3_j).astype(jnp.float32))
    d_n = jnp.sum(do3_j * (p_n @ v3_j), axis=-1, keepdims=True)
    ds_n = p_n * ((do3_j @ v3_j.T) - d_n) * jnp.float32(0.125)
    dq_n = np.asarray((ds_n @ k3_j).astype(jnp.float32))
    attention_o_naive_diffs = int(np.sum(o_n.view(np.uint32) != o_np.view(np.uint32)))
    attention_dq_naive_diffs = int(
        np.sum(dq_n.view(np.uint32) != dq_np.view(np.uint32))
    )

    # ---------- 4. Compensated Dot2 Reproducible GEMM (64x64, B=1 vs B=64) ----------
    @jax.jit
    def dot2_gemm64_jax(a_m, b_m):
        return dot2_axis0(
            jnp.broadcast_to(a_m.T[:, :, None], (64, 64, 64)),
            jnp.broadcast_to(b_m[:, None, :], (64, 64, 64)),
        )

    @jax.jit
    def dot2_gemm_row_jax(a_row, b_m):
        return dot2_axis0(jnp.broadcast_to(a_row[:, None], (64, 64)), b_m)

    raw4 = lcg_gen(0xD0726E33, 2 * 64 * 64)
    a4 = np.array(raw4[0::2], dtype=np.float32).reshape(64, 64)
    b4 = np.array(raw4[1::2], dtype=np.float32).reshape(64, 64)
    a4_j, b4_j = jnp.array(a4), jnp.array(b4)
    c_b64 = dot2_gemm64_jax(a4_j, b4_j)
    c_b64.block_until_ready()
    c_b64_np = np.asarray(c_b64)
    c_b1_rows = np.stack(
        [np.asarray(dot2_gemm_row_jax(a4_j[i], b4_j)) for i in range(64)], axis=0
    )
    b1_b64_diffs = int(np.sum(c_b1_rows.view(np.uint32) != c_b64_np.view(np.uint32)))
    h_gemm = fnv_f32_seq(c_b64_np.ravel())
    # Native matrix comparison (B=1 vs B=64 + vs Dot2)
    matmul_def_64 = np.asarray(
        lax.dot(a4_j, b4_j, precision=lax.Precision.DEFAULT).astype(jnp.float32)
    )
    matmul_def_1 = np.stack(
        [
            np.asarray(
                lax.dot(a4_j[i : i + 1], b4_j, precision=lax.Precision.DEFAULT).astype(
                    jnp.float32
                )
            )[0]
            for i in range(64)
        ],
        axis=0,
    )
    matmul_hi_64 = np.asarray(
        lax.dot(a4_j, b4_j, precision=lax.Precision.HIGHEST).astype(jnp.float32)
    )
    matmul_hi_1 = np.stack(
        [
            np.asarray(
                lax.dot(a4_j[i : i + 1], b4_j, precision=lax.Precision.HIGHEST).astype(
                    jnp.float32
                )
            )[0]
            for i in range(64)
        ],
        axis=0,
    )
    matmul_def_b1_b64 = int(
        np.sum(matmul_def_1.view(np.uint32) != matmul_def_64.view(np.uint32))
    )
    matmul_hi_b1_b64 = int(
        np.sum(matmul_hi_1.view(np.uint32) != matmul_hi_64.view(np.uint32))
    )
    matmul_hi_vs_dot2 = int(
        np.sum(matmul_hi_64.view(np.uint32) != c_b64_np.view(np.uint32))
    )

    comparison = None
    if reference is not None:
        comparison = compare_words(
            reference,
            {
                "real": re_np,
                "imag": im_np,
                "psd": psd_np,
                "L": l_np,
                "x": x_np,
                "Q": q3_j,
                "K": k3_j,
                "V": v3_j,
                "dO": do3_j,
                "P": p_j,
                "O": o_np,
                "dS": ds_j,
                "dQ": dq_np,
                "dK": dk_np,
                "dV": dv_np,
                "D": d_j,
                "C": c_b64_np,
            },
        )
    got = {
        "fft1024": h_fft,
        "psd1024": h_psd,
        "chol64_L": h_l,
        "chol64_x": h_x,
        "attention64_O": h_o,
        "attention64_dQ": h_dq,
        "attention64_dK": h_dk,
        "attention64_dV": h_dv,
        "gemm64_C": h_gemm,
    }
    mismatches = {
        k: {"got": f"{v:016x}", "exp": f"{CANONICAL_SCILIN[k]:016x}"}
        for k, v in got.items()
        if v != CANONICAL_SCILIN[k]
    }
    all_pass = (len(mismatches) == 0) and (b1_b64_diffs == 0)

    report = {
        "backend": backend,
        "devices": [str(d) for d in devs],
        "jax_version": jax.__version__,
        "jax_x64": bool(jax.config.x64_enabled),
        "arithmetic": "integer" if integer else "split",
        "reference": comparison,
        "all_checks_pass": all_pass,
        "mismatches": mismatches,
        "hashes": {k: f"{v:016x}" for k, v in got.items()},
        "dot2_gemm_b1_vs_b64_diffs": b1_b64_diffs,
        "native_comparison": {
            "fft1024_diffs": fft_naive_diffs,
            "psd1024_diffs": psd_naive_diffs,
            "chol64_L_diffs": chol_l_naive_diffs,
            "chol64_x_diffs": chol_x_naive_diffs,
            "attention64_O_diffs": attention_o_naive_diffs,
            "attention64_dQ_diffs": attention_dq_naive_diffs,
            "matmul_default_b1_vs_b64_diffs": matmul_def_b1_b64,
            "matmul_highest_b1_vs_b64_diffs": matmul_hi_b1_b64,
            "matmul_highest_vs_dot2_diffs": matmul_hi_vs_dot2,
        },
    }
    print(json.dumps(report, indent=2))
    if json_out:
        Path(json_out).write_text(json.dumps(report, indent=2) + "\n")
    if not all_pass:
        raise SystemExit(1)
    return report


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run-stdlib", action="store_true")
    ap.add_argument("--json", type=str, default=None)
    ap.add_argument(
        "--reference",
        type=Path,
        help="compare all 52352 words of build/scientific.words",
    )
    ap.add_argument(
        "--integer",
        action="store_true",
        help="use uint32 operations for matrix arithmetic and the FFT",
    )
    args = ap.parse_args()
    if args.dry_run_stdlib and (args.integer or args.reference):
        ap.error("--integer and --reference require the JAX workload")
    if args.dry_run_stdlib:
        run_stdlib_dry_run()
    else:
        run_jax_tpu_scilin(args.json, integer=args.integer, reference=args.reference)


if __name__ == "__main__":
    main()
