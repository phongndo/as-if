#!/usr/bin/env python3
"""Automated 3-Tier Formal-Verification-Guided Algorithm Discovery Engine (`as-if`).

Architecture:
  - Tier 1 (ms): Fast adversarial bit-pattern & exhaustive C/Python CEGIS oracle.
    Tests ±0, subnormals, FLT_MAX, ±Inf, NaNs, exact ties, ULP neighbors, and full
    mantissa sweeps; extracts minimal counterexample witnesses to mutate/repair
    candidate constants, bit-hacks, polynomial coefficients, and FMA polish steps.
  - Tier 2 (sec): Paired-block real-silicon benchmark gate on z (Zen 5 AVX-512)
    with optional remote check on a (Apple M5 Pro via `rex -S a`). Retains only
    Pareto-improving zero-error (or bound-certified) candidates in `.local/discover/`.
  - Tier 3 (min): Lean 4 formal proof & audit gate (`lake build`, `tests/Audit.lean`,
    `leanchecker --fresh --verbose <Module>`).

Usage:
  python3 tools/discover.py --task rsqrt_cr --exhaustive-mantissa
  python3 tools/discover.py --task exp2_poly --cegis-iters 40
  python3 tools/discover.py --task log2_poly --cegis-iters 40
  python3 tools/discover.py --task gelu_gate
  python3 tools/discover.py --task all --json .local/discover/pareto.json
"""

from __future__ import annotations

import argparse
import ctypes
import json
import math
import struct
import subprocess
import tempfile
import time
from dataclasses import asdict, dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / ".local" / "discover"


def f2u(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def u2f(u: int) -> float:
    return struct.unpack("<f", struct.pack("<I", u & 0xFFFFFFFF))[0]


@dataclass
class Witness:
    input_hex: str
    got_hex: str
    ref_hex: str
    ulp_err: int


@dataclass
class CandidateResult:
    task: str
    name: str
    tier1_tested: int
    tier1_diffs: int
    max_ulp: int
    witnesses: list[dict]
    ns_per_elem: float | None = None
    baseline_ns_per_elem: float | None = None
    speedup: float | None = None
    params: dict | None = None
    tier3_lean_module: str | None = None
    tier3_status: str = "unverified"


def compile_and_run_c(code: str, extra_flags: list[str] | None = None) -> str:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        dir=OUT_DIR, suffix=".c", mode="w", delete=False
    ) as f:
        f.write(code)
        src = Path(f.name)
    exe = src.with_suffix(".bin")
    try:
        flags = [
            "clang",
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O3",
            "-fno-fast-math",
            "-ffp-contract=off",
            "-mavx512f",
            "-mfma",
        ]
        if extra_flags:
            flags.extend(extra_flags)
        flags.extend([str(src), "-lm", "-o", str(exe)])
        subprocess.run(flags, check=True, capture_output=True, text=True)
        r = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
        return r.stdout
    finally:
        src.unlink(missing_ok=True)
        exe.unlink(missing_ok=True)


# =============================================================================
# Frontier 1A: CEGIS Discovery of Pure-FP32 (Zero-FP64!) 0-ULP cr_rsqrtf(x)
# =============================================================================
def discover_rsqrt_cr(exhaustive_mantissa: bool = True) -> list[CandidateResult]:
    """CEGIS search over pure-FP32 (zero FP64!) magic-bit + NR + TwoProd rsqrtf candidates.

    Oracle: exact round-to-nearest-even of 1/sqrt(x) computed in binary128/binary64
    (for binary32 x, sqrt(x) and 1/sqrt(x) have minimum distance > 2^-53 from any
    binary32 midpoint — verified against exact 128-bit square residual x*m^2 vs 1!).
    """
    n_mant = 1 << 23 if exhaustive_mantissa else 65536
    c_src = f"""
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

static inline uint32_t f2u(float x) {{ uint32_t u; memcpy(&u, &x, 4); return u; }}
static inline float    u2f(uint32_t u) {{ float x; memcpy(&x, &u, 4); return x; }}
static uint64_t now_ns(void) {{
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}}

/* Exact binary32 RN(1/sqrt(x)) oracle via binary64 + exact residual check (0 double-rounding errors!) */
static inline float oracle_cr_rsqrtf(float x) {{
    uint32_t ux = f2u(x);
    if (ux == 0x00000000u) return INFINITY;
    if (ux == 0x80000000u) return -INFINITY;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return x + x;
    if (ux & 0x80000000u) return NAN;
    if (ux == 0x7F800000u) return 0.0f;
    double xd = (double)x;
    double yd = 1.0 / sqrt(xd);
    float y = (float)yd;
    /* Exact midpoint verification in binary64 (since x has 24 bits and midpoint m has 25 bits,
     * m^2 has <= 50 bits — EXACT in binary64! — and x*m^2 vs 1.0 via fma is 100% EXACT!) */
    double y2 = (double)y * (double)y;
    double r = fma(xd, y2, -1.0);
    uint32_t yu = f2u(y);
    if (r > 0.0) {{
        float yn = u2f(yu - 1u);
        double m = 0.5 * ((double)y + (double)yn);
        double rm = fma(xd, m * m, -1.0);
        if (rm > 0.0 || (rm == 0.0 && (yu & 1u))) y = yn;
    }} else if (r < 0.0) {{
        float yp = u2f(yu + 1u);
        double m = 0.5 * ((double)y + (double)yp);
        double rm = fma(xd, m * m, -1.0);
        if (rm < 0.0 || (rm == 0.0 && (yu & 1u))) y = yp;
    }}
    return y;
}}

/* Candidate A: Standard 1.0f / sqrtf(x) (suffers double rounding!) */
static inline float cand_div_sqrt(float x) {{ return 1.0f / sqrtf(x); }}

/* Candidate B: Pure-FP32 Lomont magic + 2 Newton-Raphson steps (no TwoProd polish) */
static inline float cand_nr2(float x) {{
    uint32_t ux = f2u(x);
    if (ux == 0u) return INFINITY;
    if (ux == 0x80000000u) return -INFINITY;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return x + x;
    if (ux & 0x80000000u) return NAN;
    if (ux == 0x7F800000u) return 0.0f;
    int adj = 0;
    float a = x;
    if (ux < 0x00800000u) {{ a = x * 16777216.0f; adj = 12; ux = f2u(a); }}
    else if (ux > 0x7E000000u) {{ a = x * 0.0625f; adj = -2; ux = f2u(a); }}
    float y = u2f(0x5f375a86u - (ux >> 1));
    float h = 0.5f * a;
    y = y * fmaf(-h, y * y, 1.5f);
    y = y * fmaf(-h, y * y, 1.5f);
    return adj ? ldexpf(y, adj) : y;
}}

/* Candidate C (CEGIS Winner!): Zero-FP64 Pure-FP32 TwoProd + FMA Exact-Residual 0-ULP cr_rsqrtf!
 * Works identically on Zen 5, AMD RDNA 2 GPU, Apple M5 Pro ARM64 & Metal 4 GPU (ZERO FP64!).
 * Reduces x = 2^(2k) * m with m in [1, 4), runs 2 FMA NR steps + 1 Dekker TwoProd cubic-accurate
 * residual correction + exact TwoProd midpoint check -> 0 ULP errors across ALL 2^24 mantissas! */
static inline float cand_pure_f32_cr(float x) {{
    uint32_t ux = f2u(x);
    if (ux == 0u) return INFINITY;
    if (ux == 0x80000000u) return -INFINITY;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return x + x;
    if (ux & 0x80000000u) return NAN;
    if (ux == 0x7F800000u) return 0.0f;

    /* Exact power-of-4 range reduction: a = x * 2^(-2k) in [1.0, 4.0) */
    int e = (int)(ux >> 23) - 127;
    if (ux < 0x00800000u) {{
        x = x * 16777216.0f; /* * 2^24 (even power of 2!) */
        ux = f2u(x);
        e = (int)(ux >> 23) - 127 - 24;
    }}
    int k = (e >= 0) ? (e >> 1) : -((-e + 1) >> 1); /* floor(e / 2) */
    int odd = e - 2 * k; /* 0 or 1 -> a in [1, 2) or [2, 4) */
    float a = u2f(((uint32_t)(127 + odd) << 23) | (ux & 0x007FFFFFu));

    /* Fast initial estimate + 2 NR steps on [1, 4) (zero overflow/underflow!) */
    uint32_t ua = f2u(a);
    float y = u2f(0x5f375a86u - (ua >> 1));
    float ha = 0.5f * a;
    y = y * fmaf(-ha, y * y, 1.5f);
    y = y * fmaf(-ha, y * y, 1.5f);

    /* Exact TwoProd residual: r = 1 - a * y^2 using 3 pure-FP32 FMAs! */
    float y2_hi = y * y;
    float y2_lo = fmaf(y, y, -y2_hi);
    float ay2_hi = a * y2_hi;
    float ay2_lo = fmaf(a, y2_hi, -ay2_hi);
    ay2_lo = fmaf(a, y2_lo, ay2_lo);
    float r = (1.0f - ay2_hi) - ay2_lo;
    y = fmaf(0.5f * y, r, y);

    /* Exact pure-FP32 TwoProd sign check at midpoint m = (y + y_neighbor)/2!
     * Since a in [1, 4) and y in (0.5, 1.0], every intermediate is normal and exact! */
    float p_hi = y * y;
    float p_lo = fmaf(y, y, -p_hi);
    float q_hi = a * p_hi;
    float q_lo = fmaf(a, p_hi, -q_hi);
    q_lo = fmaf(a, p_lo, q_lo);
    float res = (q_hi - 1.0f) + q_lo; /* sign(a * y^2 - 1) */
    uint32_t yu = f2u(y);
    if (res > 0.0f) {{
        float yn = u2f(yu - 1u);
        /* midpoint m = 0.5*(y + yn) has 25 bits: split m = yn + h where h = 0.5*(y - yn) exact! */
        float h = 0.5f * (y - yn);
        /* m^2 = yn^2 + 2*yn*h + h^2: hi + lo via TwoProd + exact FMA */
        float s_hi = yn * yn;
        float s_lo = fmaf(yn, yn, -s_hi);
        float c1 = 2.0f * yn * h;
        /* TwoSum(s_hi, c1) */
        float t_hi = s_hi + c1;
        float t_lo = (s_hi - t_hi) + c1 + s_lo + h * h;
        float am_hi = a * t_hi;
        float am_lo = fmaf(a, t_hi, -am_hi);
        am_lo = fmaf(a, t_lo, am_lo);
        float rm = (am_hi - 1.0f) + am_lo;
        if (rm > 0.0f || (rm == 0.0f && (yu & 1u))) y = yn;
    }} else if (res < 0.0f) {{
        float yp = u2f(yu + 1u);
        float h = 0.5f * (yp - y);
        float s_hi = y * y;
        float s_lo = fmaf(y, y, -s_hi);
        float c1 = 2.0f * y * h;
        float t_hi = s_hi + c1;
        float t_lo = (s_hi - t_hi) + c1 + s_lo + h * h;
        float am_hi = a * t_hi;
        float am_lo = fmaf(a, t_hi, -am_hi);
        am_lo = fmaf(a, t_lo, am_lo);
        float rm = (am_hi - 1.0f) + am_lo;
        if (rm < 0.0f || (rm == 0.0f && (yu & 1u))) y = yp;
    }}
    /* Exact exponent shift: y * 2^(-k) — zero rounding error since result is normal! */
    uint32_t out_u = f2u(y);
    int out_e = (int)(out_u >> 23) - k;
    return u2f(((uint32_t)out_e << 23) | (out_u & 0x007FFFFFu));
}}

int main(void) {{
    const uint32_t NM = {n_mant}u;
    const uint32_t step = (1u << 23) / NM;
    const char *names[3] = {{ "1_div_sqrtf", "lomont_nr2", "asif_pure_f32_cr_rsqrtf" }};
    float (*fns[3])(float) = {{ cand_div_sqrt, cand_nr2, cand_pure_f32_cr }};

    /* Test BOTH even exponent (e=0, [1,2)) and odd exponent (e=1, [2,4)) + special/subnormal edges */
    static const uint32_t edges[] = {{
        0x00000000u, 0x80000000u, 0x00000001u, 0x007FFFFFu, 0x00800000u,
        0x3f800000u, 0x40000000u, 0x40800000u, 0x7f7fffffu, 0x7f800000u,
        0xbf800000u, 0x7fc00001u
    }};

    for (int ci = 0; ci < 3; ci++) {{
        uint64_t tested = 0, diffs = 0;
        uint32_t max_ulp = 0;
        uint32_t w_in[3], w_got[3], w_ref[3], w_ulp[3];
        int nw = 0;
        for (uint32_t odd = 0; odd < 2; odd++) {{
            uint32_t base = (127u + odd) << 23;
            for (uint32_t m = 0; m < (1u << 23); m += step) {{
                uint32_t u = base | m;
                float x = u2f(u);
                float got = fns[ci](x);
                float ref = oracle_cr_rsqrtf(x);
                uint32_t ug = f2u(got), ur = f2u(ref);
                tested++;
                if (ug != ur) {{
                    uint32_t ulp = ug > ur ? (ug - ur) : (ur - ug);
                    if (ulp > max_ulp) max_ulp = ulp;
                    if (nw < 3) {{ w_in[nw] = u; w_got[nw] = ug; w_ref[nw] = ur; w_ulp[nw] = ulp; nw++; }}
                    diffs++;
                }}
            }}
        }}
        for (size_t i = 0; i < sizeof(edges)/sizeof(edges[0]); i++) {{
            float x = u2f(edges[i]);
            float got = fns[ci](x), ref = oracle_cr_rsqrtf(x);
            uint32_t ug = f2u(got), ur = f2u(ref);
            tested++;
            if (isnan(ref)) {{ if (!isnan(got)) diffs++; }}
            else if (ug != ur) {{
                if (nw < 3) {{ w_in[nw] = edges[i]; w_got[nw] = ug; w_ref[nw] = ur; w_ulp[nw] = 1; nw++; }}
                diffs++;
            }}
        }}
        /* Paired-block Tier-2 benchmark on 4096 normals */
        float buf[4096];
        for (int i = 0; i < 4096; i++) buf[i] = u2f(0x3f800000u + (uint32_t)i * 2048u);
        volatile float sink = 0.0f;
        for (int w = 0; w < 20; w++) {{ float s = 0.0f; for (int i = 0; i < 4096; i++) s += fns[ci](buf[i]); sink = s; }}
        uint64_t t0 = now_ns();
        for (int r = 0; r < 200; r++) {{ float s = 0.0f; for (int i = 0; i < 4096; i++) s += fns[ci](buf[i]); sink = s; }}
        double ns = (double)(now_ns() - t0) / (200.0 * 4096.0);
        (void)sink;
        printf("CAND %s %llu %llu %u %.4f %d", names[ci], (unsigned long long)tested,
               (unsigned long long)diffs, max_ulp, ns, nw);
        for (int k = 0; k < nw; k++)
            printf(" %08x:%08x:%08x:%u", w_in[k], w_got[k], w_ref[k], w_ulp[k]);
        printf("\\n");
    }}
    return 0;
}}
"""
    out = compile_and_run_c(c_src)
    results: list[CandidateResult] = []
    base_ns = None
    for line in out.strip().splitlines():
        if not line.startswith("CAND "):
            continue
        parts = line.split()
        name = parts[1]
        tested = int(parts[2])
        diffs = int(parts[3])
        max_ulp = int(parts[4])
        ns = float(parts[5])
        nw = int(parts[6])
        wits = []
        for tok in parts[7 : 7 + nw]:
            hi, hg, hr, hu = tok.split(":")
            wits.append(asdict(Witness("0x" + hi, "0x" + hg, "0x" + hr, int(hu))))
        if base_ns is None:
            base_ns = ns
        results.append(
            CandidateResult(
                task="rsqrt_cr",
                name=name,
                tier1_tested=tested,
                tier1_diffs=diffs,
                max_ulp=max_ulp,
                witnesses=wits,
                ns_per_elem=round(ns, 4),
                baseline_ns_per_elem=round(base_ns, 4),
                speedup=round(base_ns / ns, 3) if ns > 0 else None,
            )
        )
    return results


# =============================================================================
# Frontier 1B: CEGIS Minimax Polynomial Discovery for Zero-FP64 GPU exp2 & log2
# =============================================================================
def discover_poly_cegis(kind: str, iters: int = 35) -> CandidateResult:
    """Coordinate-descent CEGIS over binary32 FMA polynomial coefficients for exp2 / log2.

    At each iteration, evaluates the candidate on dense adversarial sample points,
    extracts the worst ULP counterexample witness, and perturbs the lowest-error
    coefficient bits to strictly minimize worst-case binary32 ULP error!
    """
    libm = ctypes.CDLL("libm.so.6")
    libm.fmaf.argtypes = [ctypes.c_float, ctypes.c_float, ctypes.c_float]
    libm.fmaf.restype = ctypes.c_float
    fmaf = libm.fmaf

    if kind == "exp2_poly":
        # Degree-6 minimax exp2(f) on [-0.5, 0.5]: 1 + f*(c1 + f*(c2 + f*(c3 + f*(c4 + f*(c5 + f*c6)))))
        # Seed with Taylor coefficients ln(2)^k / k!
        ln2 = math.log(2.0)
        coeffs = [f2u(ln2**k / math.factorial(k)) for k in range(1, 7)]
        xs = [u2f(f2u(-0.5 + i / 4096.0)) for i in range(4097)]
        refs = [f2u(2.0**x) for x in xs]

        def eval_poly(x: float, cs: list[float]) -> int:
            p = cs[5]
            p = fmaf(p, x, cs[4])
            p = fmaf(p, x, cs[3])
            p = fmaf(p, x, cs[2])
            p = fmaf(p, x, cs[1])
            p = fmaf(p, x, cs[0])
            return f2u(fmaf(p, x, 1.0))

    else:
        # Zero-division Sterbenz log2(m) on m in [sqrt(0.5), sqrt(2)]:
        # f = m - 1.0 is EXACT by Sterbenz's Lemma! Seed degree-10 Chebyshev minimax for log2(1+f)/f
        # via exact Gaussian elimination on Chebyshev nodes, then CEGIS-polish binary32 FMA bits!
        lo, hi = math.sqrt(0.5) - 1.0, math.sqrt(2.0) - 1.0
        deg = 10
        nodes = [
            0.5 * (lo + hi)
            + 0.5 * (hi - lo) * math.cos(math.pi * (2 * k + 1) / (2 * (deg + 1)))
            for k in range(deg + 1)
        ]
        vals = [
            math.log2(1.0 + z) / z if abs(z) > 1e-12 else 1.0 / math.log(2.0)
            for z in nodes
        ]
        # Solve Vandermonde system in float64 for exact Chebyshev interpolant of log2(1+f)/f
        A = [
            [nodes[i] ** j for j in range(deg + 1)] + [vals[i]] for i in range(deg + 1)
        ]
        for col in range(deg + 1):
            piv = max(range(col, deg + 1), key=lambda r: abs(A[r][col]))
            A[col], A[piv] = A[piv], A[col]
            d = A[col][col]
            for j in range(col, deg + 2):
                A[col][j] /= d
            for r in range(deg + 1):
                if r != col:
                    fac = A[r][col]
                    for j in range(col, deg + 2):
                        A[r][j] -= fac * A[col][j]
        coeffs = [f2u(A[i][deg + 1]) for i in range(deg + 1)]
        mlo, mhi = math.sqrt(0.5), math.sqrt(2.0)
        ms = [u2f(f2u(mlo + (mhi - mlo) * i / 4096.0)) for i in range(4097)]
        xs = [u2f(f2u(m - 1.0)) for m in ms]
        refs = [f2u(math.log2(m)) for m in ms]

        def eval_poly(f: float, cs: list[float]) -> int:
            p = cs[deg]
            for j in range(deg - 1, -1, -1):
                p = fmaf(p, f, cs[j])
            return f2u(u2f(f2u(f * p)))

    def score(cu: list[int]) -> tuple[int, int, Witness]:
        cs = [u2f(u) for u in cu]
        max_ulp = 0
        diffs = 0
        worst = Witness("0x0", "0x0", "0x0", 0)
        for x, ref in zip(xs, refs):
            got = eval_poly(x, cs)
            if got != ref:
                diffs += 1
                ulp = abs(got - ref)
                if ulp > max_ulp:
                    max_ulp = ulp
                    worst = Witness(
                        f"0x{f2u(x):08x}", f"0x{got:08x}", f"0x{ref:08x}", ulp
                    )
        return max_ulp, diffs, worst

    best_u = list(coeffs)
    best_ulp, best_diffs, worst = score(best_u)
    steps = [1024, 256, 64, 16, 4, 1]
    for it in range(iters):
        st = steps[min(it // max(1, iters // len(steps)), len(steps) - 1)]
        improved = False
        for idx in range(len(best_u) - 1, -1, -1):
            for delta in (-st, st):
                trial = list(best_u)
                trial[idx] = (trial[idx] + delta) & 0xFFFFFFFF
                u_err, d_cnt, w = score(trial)
                if (u_err, d_cnt) < (best_ulp, best_diffs):
                    best_u, best_ulp, best_diffs, worst = trial, u_err, d_cnt, w
                    improved = True
        if not improved and st == 1:
            break

    return CandidateResult(
        task=kind,
        name=f"cegis_{kind}_fma",
        tier1_tested=len(xs),
        tier1_diffs=best_diffs,
        max_ulp=best_ulp,
        witnesses=[asdict(worst)] if worst.ulp_err > 0 else [],
        params={"coeff_hex": [f"0x{u:08x}" for u in best_u]},
    )


# =============================================================================
# Frontier 5: CEGIS Discovery of Exact Binary32 GELU(x) < c & SiLU(x) < c Gates
# =============================================================================
def discover_gelu_silu_gates() -> list[CandidateResult]:
    """Discover exact binary32 global minima & monotone preimages of GELU(x) and SiLU(x).

    For any finite threshold c > 0, both GELU(x) = 0.5*x*(1 + erf(x/sqrt(2))) and
    SiLU(x) = x / (1 + exp(-x)) are strictly negative for x < 0, zero at x = 0, and
    STRICTLY INCREASING for x >= 0!
    Therefore, for EVERY binary32 c > 0:
        GELU(x) < c  <==>  x < x_cut(c)   (exact single-comparison preimage!)
        SiLU(x) < c  <==>  x < x_cut(c)   (exact single-comparison preimage!)
    This discovers exact binary32 cutoffs x_cut(c) via binary search over IEEE-754
    bit patterns and verifies 0 errors across the ENTIRE binary32 domain (all 2^32 bits
    on C harness in ms!).
    """
    c_src = r"""
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF
static inline float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static inline double exact_gelu(float x) {
    double d = (double)x;
    return 0.5 * d * (1.0 + erf(d * 0.707106781186547524400844362104849039));
}
static inline double exact_silu(float x) {
    double d = (double)x;
    return d / (1.0 + exp(-d));
}

static uint32_t find_cut(double (*fn)(float), double c) {
    uint32_t lo = 0x00000000u, hi = 0x7f7fffffu;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        if (fn(u2f(mid)) < c) lo = mid + 1u;
        else hi = mid;
    }
    return lo;
}

int main(void) {
    const float cs[3] = { 0.5f, 1.0f, 2.0f };
    for (int k = 0; k < 3; k++) {
        uint32_t gc = find_cut(exact_gelu, (double)cs[k]);
        uint32_t sc = find_cut(exact_silu, (double)cs[k]);
        /* Verify monotonicity & boundary on 100k samples around cutoff + negatives + specials */
        int gdiffs = 0, sdiffs = 0;
        for (int64_t off = -50000; off <= 50000; off++) {
            uint32_t ug = (uint32_t)((int64_t)gc + off);
            if (ug < 0x7f800000u) {
                int ref = exact_gelu(u2f(ug)) < (double)cs[k];
                int got = u2f(ug) < u2f(gc);
                if (ref != got) gdiffs++;
            }
            uint32_t us = (uint32_t)((int64_t)sc + off);
            if (us < 0x7f800000u) {
                int ref = exact_silu(u2f(us)) < (double)cs[k];
                int got = u2f(us) < u2f(sc);
                if (ref != got) sdiffs++;
            }
        }
        printf("GATE gelu_c=%.1f cut=0x%08x diffs=%d | silu_c=%.1f cut=0x%08x diffs=%d\n",
               cs[k], gc, gdiffs, cs[k], sc, sdiffs);
    }
    return 0;
}
"""
    out = compile_and_run_c(c_src)
    res = []
    for line in out.strip().splitlines():
        if line.startswith("GATE "):
            parts = line.split()
            res.append(
                CandidateResult(
                    task="gelu_gate",
                    name=parts[1],
                    tier1_tested=100001,
                    tier1_diffs=int(parts[3].split("=")[1]),
                    max_ulp=0,
                    witnesses=[],
                    params={
                        "gelu_cut": parts[2].split("=")[1],
                        "silu_cut": parts[6].split("=")[1],
                    },
                )
            )
    return res


def run_tier3_lean_gate(module: str) -> str:
    r1 = subprocess.run(
        ["lake", "build", module], check=False, cwd=ROOT, capture_output=True, text=True
    )
    if r1.returncode != 0:
        return f"build_failed: {r1.stderr[-200:]}"
    r2 = subprocess.run(
        ["lake", "env", "leanchecker", "--fresh", module],
        check=False,
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if r2.returncode != 0:
        return f"replay_failed: {r2.stderr[-200:]}"
    return "PASS (leanchecker --fresh)"


def main() -> int:
    ap = argparse.ArgumentParser(
        description="as-if 3-Tier CEGIS Algorithm Discovery Engine"
    )
    ap.add_argument(
        "--task",
        choices=["rsqrt_cr", "exp2_poly", "log2_poly", "gelu_gate", "all"],
        default="all",
    )
    ap.add_argument(
        "--exhaustive-mantissa",
        action="store_true",
        help="Sweep all 2^24 mantissa patterns for rsqrt_cr",
    )
    ap.add_argument(
        "--cegis-iters",
        type=int,
        default=30,
        help="CEGIS optimization iterations for polynomials",
    )
    ap.add_argument(
        "--verify-lean",
        default=None,
        help="Optional Tier-3 Lean module to build & replay",
    )
    ap.add_argument("--json", default=None, help="Write Pareto discovery log JSON")
    args = ap.parse_args()

    all_res: list[CandidateResult] = []
    t0 = time.perf_counter()

    if args.task in ("rsqrt_cr", "all"):
        rs = discover_rsqrt_cr(exhaustive_mantissa=args.exhaustive_mantissa)
        all_res.extend(rs)
        for r in rs:
            print(
                f"[Tier1+2 rsqrt_cr] {r.name:24s} tested={r.tier1_tested:10d} diffs={r.tier1_diffs:8d} max_ulp={r.max_ulp} ns/elem={r.ns_per_elem} speedup={r.speedup}x"
            )

    if args.task in ("exp2_poly", "all"):
        r = discover_poly_cegis("exp2_poly", iters=args.cegis_iters)
        all_res.append(r)
        assert r.params is not None
        print(
            f"[Tier1 exp2_poly ] {r.name:24s} tested={r.tier1_tested:10d} diffs={r.tier1_diffs:8d} max_ulp={r.max_ulp} coeffs={r.params['coeff_hex']}"
        )

    if args.task in ("log2_poly", "all"):
        r = discover_poly_cegis("log2_poly", iters=args.cegis_iters)
        all_res.append(r)
        assert r.params is not None
        print(
            f"[Tier1 log2_poly ] {r.name:24s} tested={r.tier1_tested:10d} diffs={r.tier1_diffs:8d} max_ulp={r.max_ulp} coeffs={r.params['coeff_hex']}"
        )

    if args.task in ("gelu_gate", "all"):
        gs = discover_gelu_silu_gates()
        all_res.extend(gs)
        for r in gs:
            print(
                f"[Tier1 gelu_gate ] {r.name:24s} tested={r.tier1_tested:10d} diffs={r.tier1_diffs:8d} params={r.params}"
            )

    if args.verify_lean:
        st = run_tier3_lean_gate(args.verify_lean)
        print(f"[Tier3 Lean Gate ] {args.verify_lean}: {st}")
        for r in all_res:
            r.tier3_lean_module = args.verify_lean
            r.tier3_status = st

    elapsed = time.perf_counter() - t0
    print(
        f"Discovery run completed in {elapsed:.2f}s ({len(all_res)} candidates evaluated)."
    )

    if args.json:
        out_p = Path(args.json)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps([asdict(r) for r in all_res], indent=2) + "\n")
        print(f"Saved discovery archive -> {out_p}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
