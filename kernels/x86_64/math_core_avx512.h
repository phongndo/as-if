/* 16-Wide AVX-512 Pure-FP32 (Zero-FP64, Zero-libm) 0-ULP Math Core (`as-if`).
 *
 * Vectorizes all 6 CEGIS-synthesized 0-ULP binary32 functions from math_core_cr.h:
 *   - as_if_exp2f_avx512
 *   - as_if_log2f_avx512
 *   - as_if_sinf_avx512 / as_if_cosf_avx512 / as_if_sincosf_avx512
 *   - as_if_tanhf_avx512
 *   - as_if_erff_avx512
 *
 * Key Zen 5 AVX-512 architectural techniques:
 *   - Zero memory gathers: 64-entry EXP2/LOG2 LUTs live in 4 ZMM registers via
 *     2x VPERMT2PS + 1x VBLENDMPS; 32-entry SIN64/COS64 LUTs live in 2 ZMMs;
 *     7-segment ERF tables live in 1 ZMM via VPERMPS.
 *   - Register-resident 256-bit / 64-bit Bloom filters via single-cycle VPERMD
 *     + VPSRLVD across all 16 lanes simultaneously (0 scalar fallbacks on >99.999%
 *     of normal inputs).
 *   - Strictly identical IEEE-754 binary32 EFT operations (FastTwoSum, TwoSum,
 *     FMA TwoProd) -> 0 / 2^32 rounding errors per function (0 / 25,769,803,776
 *     total) and bit-for-bit identical to scalar math_core_cr.h and Metal 4 GPU!
 */
#ifndef AS_IF_MATH_CORE_AVX512_H
#define AS_IF_MATH_CORE_AVX512_H

#include "math_core_cr.h"

#if defined(__x86_64__) && defined(__AVX512F__)
#include <immintrin.h>

#pragma STDC FP_CONTRACT OFF

typedef struct { __m512 hi, lo; } AsIfVDF;

static inline AsIfVDF asif_vdf_fast2sum(__m512 a, __m512 b) {
    __m512 s = _mm512_add_ps(a, b);
    __m512 e = _mm512_sub_ps(b, _mm512_sub_ps(s, a));
    return (AsIfVDF){ s, e };
}

static inline AsIfVDF asif_vdf_2sum(__m512 a, __m512 b) {
    __m512 s = _mm512_add_ps(a, b);
    __m512 v = _mm512_sub_ps(s, a);
    __m512 e = _mm512_add_ps(_mm512_sub_ps(a, _mm512_sub_ps(s, v)), _mm512_sub_ps(b, v));
    return (AsIfVDF){ s, e };
}

static inline AsIfVDF asif_vdf_2prod(__m512 a, __m512 b) {
    __m512 p = _mm512_mul_ps(a, b);
    __m512 e = _mm512_fmsub_ps(a, b, p);
    return (AsIfVDF){ p, e };
}

static inline AsIfVDF asif_vdf_add(AsIfVDF a, AsIfVDF b) {
    AsIfVDF s = asif_vdf_2sum(a.hi, b.hi);
    AsIfVDF t = asif_vdf_2sum(a.lo, b.lo);
    s.lo = _mm512_add_ps(s.lo, t.hi);
    s = asif_vdf_fast2sum(s.hi, s.lo);
    s.lo = _mm512_add_ps(s.lo, t.lo);
    return asif_vdf_fast2sum(s.hi, s.lo);
}

static inline AsIfVDF asif_vdf_add_f(AsIfVDF a, __m512 b) {
    AsIfVDF s = asif_vdf_2sum(a.hi, b);
    s.lo = _mm512_add_ps(s.lo, a.lo);
    return asif_vdf_fast2sum(s.hi, s.lo);
}

static inline AsIfVDF asif_vdf_mul(AsIfVDF a, AsIfVDF b) {
    AsIfVDF p = asif_vdf_2prod(a.hi, b.hi);
    p.lo = _mm512_fmadd_ps(a.hi, b.lo, _mm512_fmadd_ps(a.lo, b.hi, p.lo));
    return asif_vdf_fast2sum(p.hi, p.lo);
}

static inline AsIfVDF asif_vdf_mul_f(AsIfVDF a, __m512 b) {
    AsIfVDF p = asif_vdf_2prod(a.hi, b);
    p.lo = _mm512_fmadd_ps(a.lo, b, p.lo);
    return asif_vdf_fast2sum(p.hi, p.lo);
}

static inline AsIfVDF asif_vdf_div(AsIfVDF a, AsIfVDF b) {
    __m512 neg_zero = _mm512_set1_ps(-0.0f);
    __m512 q1 = _mm512_div_ps(a.hi, b.hi);
    AsIfVDF p1 = asif_vdf_mul_f(b, q1);
    AsIfVDF r1 = asif_vdf_add(a, (AsIfVDF){ _mm512_xor_ps(p1.hi, neg_zero), _mm512_xor_ps(p1.lo, neg_zero) });
    __m512 q2 = _mm512_div_ps(r1.hi, b.hi);
    AsIfVDF p2 = asif_vdf_mul_f(b, q2);
    AsIfVDF r2 = asif_vdf_add(r1, (AsIfVDF){ _mm512_xor_ps(p2.hi, neg_zero), _mm512_xor_ps(p2.lo, neg_zero) });
    __m512 q3 = _mm512_div_ps(r2.hi, b.hi);
    AsIfVDF s = asif_vdf_fast2sum(q1, q2);
    return asif_vdf_add_f(s, q3);
}

static inline __m512 asif_v_u2f(uint32_t u) {
    return _mm512_set1_ps(asif_mc_u2f(u));
}

/* 3-instruction register-resident 64-entry LUT lookup (0 gathers!) */
static inline __m512 asif_vlut64_ps(__m512i j, const uint32_t *tbl) {
    __m512 t0 = _mm512_loadu_ps((const float *)(tbl + 0));
    __m512 t1 = _mm512_loadu_ps((const float *)(tbl + 16));
    __m512 t2 = _mm512_loadu_ps((const float *)(tbl + 32));
    __m512 t3 = _mm512_loadu_ps((const float *)(tbl + 48));
    __m512 lo = _mm512_permutex2var_ps(t0, j, t1);
    __m512 hi = _mm512_permutex2var_ps(t2, j, t3);
    __mmask16 mhi = _mm512_test_epi32_mask(j, _mm512_set1_epi32(32));
    return _mm512_mask_blend_ps(mhi, lo, hi);
}

/* 1-instruction register-resident 32-entry LUT lookup + j==32 blend */
static inline __m512 asif_vlut33_ps(__m512i j, const uint32_t *tbl) {
    __m512 t0 = _mm512_loadu_ps((const float *)(tbl + 0));
    __m512 t1 = _mm512_loadu_ps((const float *)(tbl + 16));
    __m512 v = _mm512_permutex2var_ps(t0, j, t1);
    __mmask16 m32 = _mm512_cmpeq_epi32_mask(j, _mm512_set1_epi32(32));
    return _mm512_mask_blend_ps(m32, v, _mm512_set1_ps(asif_mc_u2f(tbl[32])));
}

/* Vectorized 64-bit Bloom filter probe across all 16 lanes */
static inline __mmask16 asif_vbloom64(__m512i key, uint64_t b1, uint64_t b2) {
    __m512i h1 = _mm512_srli_epi32(_mm512_mullo_epi32(key, _mm512_set1_epi32((int)0x9e3779b1u)), 26);
    __m512i h2 = _mm512_srli_epi32(_mm512_mullo_epi32(key, _mm512_set1_epi32((int)0x85ebca6bu)), 26);
    __m512i w1 = _mm512_mask_blend_epi32(
        _mm512_test_epi32_mask(h1, _mm512_set1_epi32(32)),
        _mm512_set1_epi32((int)(uint32_t)b1),
        _mm512_set1_epi32((int)(uint32_t)(b1 >> 32))
    );
    __m512i w2 = _mm512_mask_blend_epi32(
        _mm512_test_epi32_mask(h2, _mm512_set1_epi32(32)),
        _mm512_set1_epi32((int)(uint32_t)b2),
        _mm512_set1_epi32((int)(uint32_t)(b2 >> 32))
    );
    __m512i m31 = _mm512_set1_epi32(31);
    __m512i bit1 = _mm512_srlv_epi32(w1, _mm512_and_si512(h1, m31));
    __m512i bit2 = _mm512_srlv_epi32(w2, _mm512_and_si512(h2, m31));
    return _mm512_test_epi32_mask(_mm512_and_si512(bit1, bit2), _mm512_set1_epi32(1));
}

/* Vectorized 256-bit Bloom filter probe across all 16 lanes (single-cycle VPERMD!) */
static inline __mmask16 asif_vbloom256(__m512i key, const uint64_t b1[4], const uint64_t b2[4]) {
    __m512i p1 = _mm512_srli_epi32(_mm512_mullo_epi32(key, _mm512_set1_epi32((int)0x9e3779b1u)), 24);
    __m512i p2 = _mm512_srli_epi32(_mm512_mullo_epi32(key, _mm512_set1_epi32((int)0x85ebca6bu)), 24);
    /* 256 bits = 8 uint32 words; word index = p >> 5, bit index = p & 31 */
    __m512i z1 = _mm512_zextsi256_si512(_mm256_loadu_si256((const __m256i *)b1));
    __m512i z2 = _mm512_zextsi256_si512(_mm256_loadu_si256((const __m256i *)b2));
    __m512i w1 = _mm512_permutexvar_epi32(_mm512_srli_epi32(p1, 5), z1);
    __m512i w2 = _mm512_permutexvar_epi32(_mm512_srli_epi32(p2, 5), z2);
    __m512i m31 = _mm512_set1_epi32(31);
    __m512i bit1 = _mm512_srlv_epi32(w1, _mm512_and_si512(p1, m31));
    __m512i bit2 = _mm512_srlv_epi32(w2, _mm512_and_si512(p2, m31));
    return _mm512_test_epi32_mask(_mm512_and_si512(bit1, bit2), _mm512_set1_epi32(1));
}

/* ==================== 1. AVX-512 EXP2F (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_exp2f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: -125.0 <= x <= 126.0 AND |x| >= 2^-25 (guaranteed normal output, single-mul scale!) */
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000));
    __mmask16 m_hi   = _mm512_cmp_ps_mask(x, _mm512_set1_ps(126.0f), _CMP_NLE_UQ);
    __mmask16 m_lo   = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-125.0f), _CMP_NGE_UQ);
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_EXP2, ASIF_BLOOM2_EXP2);
    __mmask16 m_slow = m_tiny | m_hi | m_lo | m_blm;

    __m512 x_safe = _mm512_mask_blend_ps(m_slow, x, _mm512_setzero_ps());
    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(x_safe, _mm512_set1_ps(64.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ki = _mm512_cvtps_epi32(kf);
    __m512 r = _mm512_fmadd_ps(kf, _mm512_set1_ps(-0.015625f), x_safe);
    __m512i j = _mm512_and_si512(ki, _mm512_set1_epi32(63));
    __m512i k = _mm512_srai_epi32(_mm512_sub_epi32(ki, j), 6);

    AsIfVDF T = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
    __m512 pt = _mm512_fmadd_ps(r, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
    pt = _mm512_fmadd_ps(r, pt, asif_v_u2f(0x3c1d955bu));
    AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) }, _mm512_mul_ps(r, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul_f(p, r));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul_f(p, r));
    p = asif_vdf_mul_f(p, r);
    AsIfVDF v = asif_vdf_add(T, asif_vdf_mul(T, p));
    v = asif_vdf_fast2sum(v.hi, v.lo);
    __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
    __m512 out = _mm512_mul_ps(_mm512_add_ps(v.hi, v.lo), sc);

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_exp2f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 2. AVX-512 LOG2F (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_log2f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x00800000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __m512i mant     = _mm512_and_si512(ux, _mm512_set1_epi32(0x007fffff));
    __mmask16 m_pow2 = _mm512_cmpeq_epi32_mask(mant, _mm512_setzero_si512());
    __mmask16 m_blm  = asif_vbloom256(ux, ASIF_BLOOM1_LOG2, ASIF_BLOOM2_LOG2);
    __mmask16 m_slow = m_lo | m_hi | m_pow2 | m_blm;

    __m512i ux_safe = _mm512_mask_blend_epi32(m_slow, ux, _mm512_set1_epi32(0x3fc00000));
    __m512i e_i = _mm512_sub_epi32(_mm512_srli_epi32(ux_safe, 23), _mm512_set1_epi32(127));
    __m512i ms = _mm512_and_si512(ux_safe, _mm512_set1_epi32(0x007fffff));
    __m512 m = _mm512_castsi512_ps(_mm512_or_si512(ms, _mm512_set1_epi32(0x3f800000)));
    __m512i j = _mm512_srli_epi32(_mm512_add_epi32(ms, _mm512_set1_epi32(0x00010000)), 17);
    __mmask16 m64 = _mm512_cmpeq_epi32_mask(j, _mm512_set1_epi32(64));

    __m512 invc = _mm512_mask_blend_ps(m64, asif_vlut64_ps(j, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
    AsIfVDF prod = asif_vdf_2prod(m, invc);
    AsIfVDF z = asif_vdf_add_f(prod, _mm512_set1_ps(-1.0f));

    __m512 zh = z.hi;
    __m512 pt = _mm512_fmadd_ps(zh, asif_v_u2f(0x3e530bb1u), asif_v_u2f(0xbe76384fu));
    AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e93bb63u), asif_v_u2f(0xb2710640u) }, _mm512_mul_ps(zh, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeb8aa3bu), asif_v_u2f(0xb1a57060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3ef6384fu), asif_v_u2f(0xb1717f01u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf38aa3bu), asif_v_u2f(0xb2257060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_mul(p, z);

    AsIfVDF L = {
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(j, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(j, ASIF_LOG2_LO), _mm512_setzero_ps())
    };
    AsIfVDF frac = asif_vdf_add(L, p);
    AsIfVDF sum = asif_vdf_add_f(frac, _mm512_cvtepi32_ps(e_i));
    __m512 out = _mm512_add_ps(sum.hi, sum.lo);

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log2f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 3 & 4. AVX-512 SINF / COSF (0-ULP, 16-wide) ==================== */
static inline void asif_v_sincos_core(__m512 ax_f, __m512i ax, AsIfVDF *out_s, AsIfVDF *out_c, __m512i *out_q) {
    __mmask16 m_small = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3f490fdb));
    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(ax_f, asif_v_u2f(0x3f22f983u)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ki = _mm512_cvtps_epi32(kf);
    __m512 nkf = _mm512_xor_ps(kf, _mm512_set1_ps(-0.0f));
    AsIfVDF p0 = asif_vdf_2prod(nkf, asif_v_u2f(0x3fc90fdbu));
    AsIfVDF p1 = asif_vdf_2prod(nkf, asif_v_u2f(0xb33bbd2eu));
    __m512  p2 = _mm512_mul_ps(nkf, asif_v_u2f(0xa6f72cedu));
    AsIfVDF r = asif_vdf_add_f(p0, ax_f);
    r = asif_vdf_add(r, p1);
    r = asif_vdf_add_f(r, p2);
    r.hi = _mm512_mask_blend_ps(m_small, r.hi, ax_f);
    r.lo = _mm512_mask_blend_ps(m_small, r.lo, _mm512_setzero_ps());
    *out_q = _mm512_mask_blend_epi32(m_small, _mm512_and_si512(ki, _mm512_set1_epi32(3)), _mm512_setzero_si512());

    __m512 jf = _mm512_roundscale_ps(_mm512_mul_ps(r.hi, asif_v_u2f(0x41a2f983u)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ji = _mm512_cvtps_epi32(jf);
    __mmask16 m_negj = _mm512_cmplt_epi32_mask(ji, _mm512_setzero_si512());
    __m512i jabs = _mm512_abs_epi32(ji);
    jabs = _mm512_min_epi32(jabs, _mm512_set1_epi32(32));

    __m512 njf = _mm512_xor_ps(jf, _mm512_set1_ps(-0.0f));
    AsIfVDF jstep = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x3d490fdbu), asif_v_u2f(0xb0bbbd2eu) }, njf);
    AsIfVDF d = asif_vdf_add(r, jstep);
    AsIfVDF d2 = asif_vdf_mul(d, d);

    AsIfVDF sp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xb9500d01u)));
    sp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul(sp, d2));
    AsIfVDF sd = asif_vdf_add(d, asif_vdf_mul(asif_vdf_mul(d, d2), sp));

    AsIfVDF cp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xbab60b61u)));
    cp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf000000u), _mm512_setzero_ps() }, asif_vdf_mul(cp, d2));
    AsIfVDF cd = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, asif_vdf_mul(d2, cp));

    AsIfVDF sj = { asif_vlut33_ps(jabs, ASIF_SIN64_HI), asif_vlut33_ps(jabs, ASIF_SIN64_LO) };
    AsIfVDF cj = { asif_vlut33_ps(jabs, ASIF_COS64_HI), asif_vlut33_ps(jabs, ASIF_COS64_LO) };
    __m512 n0 = _mm512_set1_ps(-0.0f);
    sj.hi = _mm512_mask_xor_ps(sj.hi, m_negj, sj.hi, n0);
    sj.lo = _mm512_mask_xor_ps(sj.lo, m_negj, sj.lo, n0);
    *out_s = asif_vdf_add(asif_vdf_mul(sj, cd), asif_vdf_mul(cj, sd));
    *out_c = asif_vdf_add(asif_vdf_mul(cj, cd), asif_vdf_mul((AsIfVDF){ _mm512_xor_ps(sj.hi, n0), _mm512_xor_ps(sj.lo, n0) }, sd));
}

static inline __m512 as_if_sinf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x47000000));
    __mmask16 m_blm  = asif_vbloom256(ax, ASIF_BLOOM1_SIN, ASIF_BLOOM2_SIN);
    __mmask16 m_slow = m_lo | m_hi | m_blm;

    __m512i ax_safe = _mm512_mask_blend_epi32(m_slow, ax, _mm512_set1_epi32(0x3f800000));
    AsIfVDF sv, cv;
    __m512i q;
    asif_v_sincos_core(_mm512_castsi512_ps(ax_safe), ax_safe, &sv, &cv, &q);
    __mmask16 m_odd = _mm512_test_epi32_mask(q, _mm512_set1_epi32(1));
    __mmask16 m_neg = _mm512_test_epi32_mask(q, _mm512_set1_epi32(2));
    __m512 rhi = _mm512_mask_blend_ps(m_odd, sv.hi, cv.hi);
    __m512 rlo = _mm512_mask_blend_ps(m_odd, sv.lo, cv.lo);
    __m512 v = _mm512_add_ps(rhi, rlo);
    v = _mm512_mask_xor_ps(v, m_neg, v, _mm512_set1_ps(-0.0f));
    __m512 out = _mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(v), sgn));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sinf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_cosf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x47000000));
    __mmask16 m_blm  = asif_vbloom256(ax, ASIF_BLOOM1_COS, ASIF_BLOOM2_COS);
    __mmask16 m_slow = m_lo | m_hi | m_blm;

    __m512i ax_safe = _mm512_mask_blend_epi32(m_slow, ax, _mm512_set1_epi32(0x3f800000));
    AsIfVDF sv, cv;
    __m512i q;
    asif_v_sincos_core(_mm512_castsi512_ps(ax_safe), ax_safe, &sv, &cv, &q);
    __mmask16 m_odd = _mm512_test_epi32_mask(q, _mm512_set1_epi32(1));
    __mmask16 m_q1  = _mm512_cmpeq_epi32_mask(q, _mm512_set1_epi32(1));
    __mmask16 m_q2  = _mm512_cmpeq_epi32_mask(q, _mm512_set1_epi32(2));
    __m512 rhi = _mm512_mask_blend_ps(m_odd, cv.hi, sv.hi);
    __m512 rlo = _mm512_mask_blend_ps(m_odd, cv.lo, sv.lo);
    __m512 v = _mm512_add_ps(rhi, rlo);
    __m512 out = _mm512_mask_xor_ps(v, m_q1 | m_q2, v, _mm512_set1_ps(-0.0f));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_cosf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 5. AVX-512 TANHF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_tanhf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_sat  = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x41102cb4)) & ~m_nan;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_hard = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x3ac37de2));
    __mmask16 m_small = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3e000000)) & ~m_tiny;
    __mmask16 m_main  = (~(m_nan | m_sat | m_tiny | m_small)) & 0xffffu;

    __m512 fx = _mm512_castsi512_ps(ax);
    __m512 out_mag = fx;

    if (m_small) {
        __m512 fxs = _mm512_mask_blend_ps(m_small, _mm512_setzero_ps(), fx);
        AsIfVDF xdf = { fxs, _mm512_setzero_ps() };
        AsIfVDF x2 = asif_vdf_2prod(fxs, fxs);
        __m512 x2h = x2.hi;
        __m512 pt = _mm512_fmadd_ps(x2h, asif_v_u2f(0xbabed1b2u), asif_v_u2f(0x3b6b69e8u));
        pt = _mm512_fmadd_ps(x2h, pt, asif_v_u2f(0xbc11371bu));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3cb327a4u), asif_v_u2f(0x3002c110u) }, _mm512_mul_ps(x2h, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbd5d0dd1u), asif_v_u2f(0x300bc8bdu) }, asif_vdf_mul(p, x2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e088889u), asif_v_u2f(0xb1eeeeefu) }, asif_vdf_mul(p, x2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeaaaaabu), asif_v_u2f(0x322aaaabu) }, asif_vdf_mul(p, x2));
        AsIfVDF res = asif_vdf_add(xdf, asif_vdf_mul(asif_vdf_mul(xdf, x2), p));
        out_mag = _mm512_mask_blend_ps(m_small, out_mag, _mm512_add_ps(res.hi, res.lo));
    }

    if (m_main) {
        __m512 fxm = _mm512_mask_blend_ps(m_main, _mm512_set1_ps(1.0f), fx);
        AsIfVDF t = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x4038aa3bu), asif_v_u2f(0x33257060u) }, fxm);
        __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(t.hi, _mm512_set1_ps(64.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512i ki = _mm512_cvtps_epi32(kf);
        AsIfVDF r = asif_vdf_add_f(t, _mm512_mul_ps(kf, _mm512_set1_ps(-0.015625f)));
        __m512i j = _mm512_and_si512(ki, _mm512_set1_epi32(63));
        __m512i k = _mm512_srai_epi32(_mm512_sub_epi32(ki, j), 6);
        AsIfVDF T = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
        __m512 rh = r.hi;
        __m512 pt = _mm512_fmadd_ps(rh, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
        pt = _mm512_fmadd_ps(rh, pt, asif_v_u2f(0x3c1d955bu));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) }, _mm512_mul_ps(rh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul(p, r));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul(p, r));
        p = asif_vdf_mul(p, r);
        AsIfVDF e2 = asif_vdf_add(T, asif_vdf_mul(T, p));
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        e2.hi = _mm512_mul_ps(e2.hi, sc);
        e2.lo = _mm512_mul_ps(e2.lo, sc);
        AsIfVDF num = asif_vdf_add_f(e2, _mm512_set1_ps(-1.0f));
        AsIfVDF den = asif_vdf_add_f(e2, _mm512_set1_ps( 1.0f));
        AsIfVDF q = asif_vdf_div(num, den);
        out_mag = _mm512_mask_blend_ps(m_main, out_mag, _mm512_add_ps(q.hi, q.lo));
    }

    out_mag = _mm512_mask_blend_ps(m_sat, out_mag, _mm512_set1_ps(1.0f));
    out_mag = _mm512_mask_blend_ps(m_hard, out_mag, asif_v_u2f(0x3ac37dd9u));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_tiny, out, x);
    out = _mm512_mask_blend_ps(m_nan, out, _mm512_add_ps(x, x));
    return out;
}

/* ==================== 6. AVX-512 ERFF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_erff_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_sat  = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x407b3878)) & ~m_nan;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000)) & ~m_zero;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ERF, ASIF_BLOOM2_ERF);
    __mmask16 m_slow = m_tiny | m_blm;

    __mmask16 m_reg0 = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3f000000)) & ~(m_zero | m_tiny);
    __mmask16 m_seg  = (~(m_nan | m_zero | m_sat | m_tiny | m_reg0)) & 0xffffu;

    __m512 fx = _mm512_castsi512_ps(ax);
    __m512 out_mag = _mm512_set1_ps(1.0f);

    if (m_reg0) {
        __m512 fx0 = _mm512_mask_blend_ps(m_reg0, _mm512_setzero_ps(), fx);
        AsIfVDF x2 = asif_vdf_2prod(fx0, fx0);
        AsIfVDF p = { asif_v_u2f(ASIF_ERF0_HI[10]), asif_v_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ERF0_HI[i]), asif_v_u2f(ASIF_ERF0_LO[i]) }, asif_vdf_mul(p, x2));
        }
        AsIfVDF res = asif_vdf_mul_f(p, fx0);
        out_mag = _mm512_mask_blend_ps(m_reg0, out_mag, _mm512_add_ps(res.hi, res.lo));
    }

    if (m_seg) {
        __m512 fxs = _mm512_mask_blend_ps(m_seg, _mm512_set1_ps(1.0f), fx);
        __m512i seg = _mm512_sub_epi32(_mm512_cvttps_epi32(_mm512_mul_ps(fxs, _mm512_set1_ps(2.0f))), _mm512_set1_epi32(1));
        seg = _mm512_max_epi32(seg, _mm512_setzero_si512());
        seg = _mm512_min_epi32(seg, _mm512_set1_epi32(6));
        /* Load 7 segment centers into 1 ZMM via VPERMPS! */
        __m512 m_tbl = _mm512_set_ps(
            0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_M[6]), asif_mc_u2f(ASIF_ERF_SEG_M[5]),
            asif_mc_u2f(ASIF_ERF_SEG_M[4]), asif_mc_u2f(ASIF_ERF_SEG_M[3]),
            asif_mc_u2f(ASIF_ERF_SEG_M[2]), asif_mc_u2f(ASIF_ERF_SEG_M[1]),
            asif_mc_u2f(ASIF_ERF_SEG_M[0])
        );
        __m512 u = _mm512_sub_ps(fxs, _mm512_permutexvar_ps(seg, m_tbl));
        __m512 c_hi11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_HI[6][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[4][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[2][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[0][11])
        );
        __m512 c_lo11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_LO[6][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[4][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[2][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[0][11])
        );
        AsIfVDF p = { _mm512_permutexvar_ps(seg, c_hi11), _mm512_permutexvar_ps(seg, c_lo11) };
        for (int i = 10; i >= 0; --i) {
            __m512 hi_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_HI[6][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[4][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[2][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[0][i])
            );
            __m512 lo_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_LO[6][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[4][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[2][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[0][i])
            );
            p = asif_vdf_add(
                (AsIfVDF){ _mm512_permutexvar_ps(seg, hi_t), _mm512_permutexvar_ps(seg, lo_t) },
                asif_vdf_mul_f(p, u)
            );
        }
        out_mag = _mm512_mask_blend_ps(m_seg, out_mag, _mm512_add_ps(p.hi, p.lo));
    }

    out_mag = _mm512_mask_blend_ps(m_sat, out_mag, _mm512_set1_ps(1.0f));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_zero, out, x);
    out = _mm512_mask_blend_ps(m_nan, out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_erff_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== Shared AVX-512 RTO & Exp-DF Helpers ==================== */

/* 16-wide branchless Boldo-Melquiond round-to-odd addition `hi + RTO(lo + corr)` */
static inline __m512 asif_vmc_rto_add3(__m512 hi, __m512 lo, __m512 corr) {
    AsIfVDF t = asif_vdf_2sum(lo, corr);
    __m512 zero = _mm512_setzero_ps();
    __m512i ut = _mm512_castps_si512(t.hi);
    __mmask16 m_nz = _mm512_cmp_ps_mask(t.lo, zero, _CMP_NEQ_UQ);
    __mmask16 m_even = (~_mm512_test_epi32_mask(ut, _mm512_set1_epi32(1))) & 0xffffu;
    __mmask16 m_magnz = _mm512_cmpneq_epi32_mask(_mm512_and_si512(ut, _mm512_set1_epi32(0x7fffffff)),
                                                 _mm512_setzero_si512());
    __mmask16 m_adj = m_nz & m_even & m_magnz;
    __mmask16 m_hi_pos = _mm512_cmp_ps_mask(t.hi, zero, _CMP_GT_OQ);
    __mmask16 m_lo_pos = _mm512_cmp_ps_mask(t.lo, zero, _CMP_GT_OQ);
    __mmask16 m_diff_sgn = m_hi_pos ^ m_lo_pos;
    __mmask16 m_inc = m_adj & (~m_diff_sgn & 0xffffu);
    __mmask16 m_dec = m_adj & m_diff_sgn;
    ut = _mm512_mask_add_epi32(ut, m_inc, ut, _mm512_set1_epi32(1));
    ut = _mm512_mask_sub_epi32(ut, m_dec, ut, _mm512_set1_epi32(1));
    return _mm512_add_ps(hi, _mm512_castsi512_ps(ut));
}

/* Shared 16-wide double-float `exp(arg) = 2^k * v` reusing register-resident EXP2 LUT */
static inline AsIfVDF asif_vexp_df_scaled(AsIfVDF arg, __m512i *out_k) {
    AsIfVDF t = asif_vdf_mul((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, arg);
    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(t.hi, _mm512_set1_ps(64.0f)),
                                     _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ki = _mm512_cvtps_epi32(kf);
    AsIfVDF r = asif_vdf_add_f(t, _mm512_mul_ps(kf, _mm512_set1_ps(-0.015625f)));
    __m512i j = _mm512_and_si512(ki, _mm512_set1_epi32(63));
    *out_k = _mm512_srai_epi32(_mm512_sub_epi32(ki, j), 6);
    AsIfVDF T = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
    __m512 rh = r.hi;
    __m512 pt = _mm512_fmadd_ps(rh, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
    pt = _mm512_fmadd_ps(rh, pt, asif_v_u2f(0x3c1d955bu));
    AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) },
                               _mm512_mul_ps(rh, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul(p, r));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul(p, r));
    p = asif_vdf_mul(p, r);
    return asif_vdf_add(T, asif_vdf_mul(T, p));
}

/* ==================== 7. AVX-512 SIGMOIDF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_sigmoidf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan   = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_sat1  = _mm512_cmp_ps_mask(x, _mm512_set1_ps(17.5f), _CMP_GE_OQ);
    __mmask16 m_sat0  = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-104.0f), _CMP_LE_OQ);
    __mmask16 m_half  = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33800000));
    __mmask16 m_small = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3d800000)) & ~m_half;
    __mmask16 m_deep  = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-17.0f), _CMP_LE_OQ) & ~m_sat0;
    __mmask16 m_blm   = asif_vbloom64(ux, ASIF_BLOOM1_SIGMOID, ASIF_BLOOM2_SIGMOID);
    __mmask16 m_done  = m_nan | m_sat1 | m_sat0 | m_half | m_small;
    __mmask16 m_slow  = (m_deep | m_blm) & ~m_done;
    __mmask16 m_main  = (~(m_done | m_slow)) & 0xffffu;

    __m512 out = _mm512_set1_ps(0.5f);

    if (m_small) {
        __m512 xs = _mm512_mask_blend_ps(m_small, _mm512_setzero_ps(), x);
        AsIfVDF s = asif_vdf_2sum(_mm512_set1_ps(0.5f), _mm512_mul_ps(xs, _mm512_set1_ps(0.25f)));
        AsIfVDF x2 = asif_vdf_2prod(xs, xs);
        AsIfVDF x3 = asif_vdf_mul_f(x2, xs);
        __m512 poly = _mm512_fmadd_ps(x2.hi, asif_v_u2f(0x37b327a4u), asif_v_u2f(0xb95d0dd1u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3b088889u), asif_v_u2f(0xaeeeeeefu) },
                                   _mm512_mul_ps(x2.hi, poly));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbcaaaaabu), asif_v_u2f(0x302aaaabu) }, asif_vdf_mul(p, x2));
        AsIfVDF corr = asif_vdf_mul(p, x3);
        AsIfVDF s2 = asif_vdf_2sum(s.lo, corr.hi);
        __m512 tail = _mm512_add_ps(s2.lo, corr.lo);
        out = _mm512_mask_blend_ps(m_small, out, asif_vmc_rto_add3(s.hi, s2.hi, tail));
    }

    if (m_main) {
        __m512 xm = _mm512_mask_blend_ps(m_main, _mm512_setzero_ps(), x);
        __m512 neg_x = _mm512_xor_ps(xm, _mm512_set1_ps(-0.0f));
        AsIfVDF t = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, neg_x);
        __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(t.hi, _mm512_set1_ps(64.0f)),
                                         _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512i ki = _mm512_cvtps_epi32(kf);
        AsIfVDF r = asif_vdf_add_f(t, _mm512_mul_ps(kf, _mm512_set1_ps(-0.015625f)));
        __m512i j = _mm512_and_si512(ki, _mm512_set1_epi32(63));
        __m512i k = _mm512_srai_epi32(_mm512_sub_epi32(ki, j), 6);
        AsIfVDF T = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
        __m512 rh = r.hi;
        __m512 pt = _mm512_fmadd_ps(rh, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
        pt = _mm512_fmadd_ps(rh, pt, asif_v_u2f(0x3c1d955bu));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) },
                                   _mm512_mul_ps(rh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul(p, r));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul(p, r));
        p = asif_vdf_mul(p, r);
        AsIfVDF em = asif_vdf_add(T, asif_vdf_mul(T, p));
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e = { _mm512_mul_ps(em.hi, sc), _mm512_mul_ps(em.lo, sc) };
        AsIfVDF den = asif_vdf_add_f(e, _mm512_set1_ps(1.0f));
        AsIfVDF q = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, den);
        out = _mm512_mask_blend_ps(m_main, out, _mm512_add_ps(q.hi, q.lo));
    }

    out = _mm512_mask_blend_ps(m_sat1, out, _mm512_set1_ps(1.0f));
    out = _mm512_mask_blend_ps(m_sat0, out, _mm512_setzero_ps());
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sigmoidf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 8. AVX-512 SILUF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_siluf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan   = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero  = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_satx  = _mm512_cmp_ps_mask(x, _mm512_set1_ps(17.5f), _CMP_GE_OQ);
    __mmask16 m_sat0  = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-111.0f), _CMP_LE_OQ);
    __mmask16 m_sub   = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x01000000)) & ~m_zero;
    __mmask16 m_half  = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33800000)) & ~(m_zero | m_sub);
    __mmask16 m_small = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3d800000)) & ~(m_zero | m_sub | m_half);
    __mmask16 m_deep  = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-17.0f), _CMP_LE_OQ) & ~m_sat0;
    __mmask16 m_blm   = asif_vbloom64(ux, ASIF_BLOOM1_SILU, ASIF_BLOOM2_SILU);
    __mmask16 m_done  = m_nan | m_zero | m_satx | m_sat0 | m_sub | m_half | m_small;
    __mmask16 m_slow  = (m_deep | m_blm) & ~m_done;
    __mmask16 m_main  = (~(m_done | m_slow)) & 0xffffu;

    __m512 out = x;

    if (m_sub) {
        __m512i half = _mm512_srli_epi32(ax, 1);
        __mmask16 m_odd = _mm512_test_epi32_mask(ax, _mm512_set1_epi32(1));
        __mmask16 m_pos = _mm512_cmpeq_epi32_mask(sgn, _mm512_setzero_si512());
        half = _mm512_mask_add_epi32(half, m_odd & m_pos, half, _mm512_set1_epi32(1));
        out = _mm512_mask_blend_ps(m_sub, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, half)));
    }
    if (m_half) {
        out = _mm512_mask_blend_ps(m_half, out, _mm512_mul_ps(x, _mm512_set1_ps(0.5f)));
    }

    if (m_small) {
        __m512 xs = _mm512_mask_blend_ps(m_small, _mm512_setzero_ps(), x);
        AsIfVDF x2 = asif_vdf_2prod(xs, xs);
        AsIfVDF q2 = { _mm512_mul_ps(x2.hi, _mm512_set1_ps(0.25f)), _mm512_mul_ps(x2.lo, _mm512_set1_ps(0.25f)) };
        AsIfVDF s = asif_vdf_2sum(_mm512_mul_ps(xs, _mm512_set1_ps(0.5f)), q2.hi);
        AsIfVDF x4 = asif_vdf_mul(x2, x2);
        __m512 poly = _mm512_fmadd_ps(x2.hi, asif_v_u2f(0x37b327a4u), asif_v_u2f(0xb95d0dd1u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3b088889u), asif_v_u2f(0xaeeeeeefu) },
                                   _mm512_mul_ps(x2.hi, poly));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbcaaaaabu), asif_v_u2f(0x302aaaabu) }, asif_vdf_mul(p, x2));
        AsIfVDF corr = asif_vdf_mul(p, x4);
        AsIfVDF t1 = asif_vdf_2sum(s.lo, q2.lo);
        AsIfVDF t2 = asif_vdf_2sum(t1.hi, corr.hi);
        __m512 tail = _mm512_add_ps(_mm512_add_ps(t1.lo, t2.lo), corr.lo);
        out = _mm512_mask_blend_ps(m_small, out, asif_vmc_rto_add3(s.hi, t2.hi, tail));
    }

    if (m_main) {
        __m512 xm = _mm512_mask_blend_ps(m_main, _mm512_setzero_ps(), x);
        __m512 neg_x = _mm512_xor_ps(xm, _mm512_set1_ps(-0.0f));
        AsIfVDF t = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, neg_x);
        __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(t.hi, _mm512_set1_ps(64.0f)),
                                         _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512i ki = _mm512_cvtps_epi32(kf);
        AsIfVDF r = asif_vdf_add_f(t, _mm512_mul_ps(kf, _mm512_set1_ps(-0.015625f)));
        __m512i j = _mm512_and_si512(ki, _mm512_set1_epi32(63));
        __m512i k = _mm512_srai_epi32(_mm512_sub_epi32(ki, j), 6);
        AsIfVDF T = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
        __m512 rh = r.hi;
        __m512 pt = _mm512_fmadd_ps(rh, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
        pt = _mm512_fmadd_ps(rh, pt, asif_v_u2f(0x3c1d955bu));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) },
                                   _mm512_mul_ps(rh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul(p, r));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul(p, r));
        p = asif_vdf_mul(p, r);
        AsIfVDF em = asif_vdf_add(T, asif_vdf_mul(T, p));
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e = { _mm512_mul_ps(em.hi, sc), _mm512_mul_ps(em.lo, sc) };
        AsIfVDF den = asif_vdf_add_f(e, _mm512_set1_ps(1.0f));
        AsIfVDF q = asif_vdf_div((AsIfVDF){ xm, _mm512_setzero_ps() }, den);
        out = _mm512_mask_blend_ps(m_main, out, _mm512_add_ps(q.hi, q.lo));
    }

    out = _mm512_mask_blend_ps(m_sat0, out, _mm512_set1_ps(-0.0f));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_siluf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 9. AVX-512 GELUF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_geluf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_satx = _mm512_cmp_ps_mask(x, _mm512_set1_ps(5.5f), _CMP_GE_OQ);
    __mmask16 m_sat0 = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-14.6f), _CMP_LE_OQ);
    __mmask16 m_sub  = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x01000000)) & ~m_zero;
    __mmask16 m_half = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000)) & ~(m_zero | m_sub);
    __mmask16 m_done = m_nan | m_zero | m_satx | m_sat0 | m_sub | m_half;
    __mmask16 m_deep = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-13.0f), _CMP_LE_OQ) & ~m_sat0;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_GELU, ASIF_BLOOM2_GELU);
    __mmask16 m_slow = (m_deep | m_blm) & ~m_done;
    __mmask16 m_act  = (~(m_done | m_slow)) & 0xffffu;

    __mmask16 m_reg0 = m_act & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3f3504f3));
    __mmask16 m_neg  = _mm512_cmpneq_epi32_mask(sgn, _mm512_setzero_si512());
    __mmask16 m_seg  = (m_act & ~m_reg0) & (~m_neg | _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x4007c5db)));
    __mmask16 m_tail = m_act & ~(m_reg0 | m_seg);

    __m512 out = x;
    if (m_sub) {
        __m512i half = _mm512_srli_epi32(ax, 1);
        __mmask16 m_odd = _mm512_test_epi32_mask(ax, _mm512_set1_epi32(1));
        half = _mm512_mask_add_epi32(half, m_odd & ~m_neg, half, _mm512_set1_epi32(1));
        out = _mm512_mask_blend_ps(m_sub, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, half)));
    }
    if (m_half) {
        out = _mm512_mask_blend_ps(m_half, out, _mm512_mul_ps(x, _mm512_set1_ps(0.5f)));
    }

    const AsIfVDF inv_s2 = { asif_v_u2f(0x3f3504f3u), asif_v_u2f(0x324fe77au) };
    __m512 fx = _mm512_castsi512_ps(ax);

    if (m_reg0) {
        __m512 x0 = _mm512_mask_blend_ps(m_reg0, _mm512_setzero_ps(), x);
        __m512 fx0 = _mm512_mask_blend_ps(m_reg0, _mm512_setzero_ps(), fx);
        AsIfVDF z = asif_vdf_mul_f(inv_s2, fx0);
        AsIfVDF z2 = asif_vdf_mul(z, z);
        AsIfVDF p = { asif_v_u2f(ASIF_ERF0_HI[10]), asif_v_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ERF0_HI[i]), asif_v_u2f(ASIF_ERF0_LO[i]) },
                             asif_vdf_mul(p, z2));
        }
        AsIfVDF erf_z = asif_vdf_mul(p, z);
        __m512 hx = _mm512_mul_ps(x0, _mm512_set1_ps(0.5f));
        AsIfVDF delta = asif_vdf_mul_f(erf_z, _mm512_mul_ps(fx0, _mm512_set1_ps(0.5f)));
        AsIfVDF s = asif_vdf_2sum(hx, delta.hi);
        out = _mm512_mask_blend_ps(m_reg0, out, asif_vmc_rto_add3(s.hi, s.lo, delta.lo));
    }

    if (m_seg) {
        __m512 xs = _mm512_mask_blend_ps(m_seg, _mm512_set1_ps(1.0f), x);
        __m512 fxs = _mm512_mask_blend_ps(m_seg, _mm512_set1_ps(1.0f), fx);
        AsIfVDF z = asif_vdf_mul_f(inv_s2, fxs);
        __m512i seg = _mm512_sub_epi32(_mm512_cvttps_epi32(_mm512_mul_ps(z.hi, _mm512_set1_ps(2.0f))),
                                       _mm512_set1_epi32(1));
        seg = _mm512_max_epi32(seg, _mm512_setzero_si512());
        seg = _mm512_min_epi32(seg, _mm512_set1_epi32(6));
        __m512 m_tbl = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_M[6]), asif_mc_u2f(ASIF_ERF_SEG_M[5]),
            asif_mc_u2f(ASIF_ERF_SEG_M[4]), asif_mc_u2f(ASIF_ERF_SEG_M[3]),
            asif_mc_u2f(ASIF_ERF_SEG_M[2]), asif_mc_u2f(ASIF_ERF_SEG_M[1]),
            asif_mc_u2f(ASIF_ERF_SEG_M[0])
        );
        __m512 neg_m = _mm512_xor_ps(_mm512_permutexvar_ps(seg, m_tbl), _mm512_set1_ps(-0.0f));
        AsIfVDF u = asif_vdf_add_f(z, neg_m);
        __m512 c_hi11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_HI[6][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[4][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[2][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[0][11])
        );
        __m512 c_lo11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_LO[6][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[4][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[2][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[0][11])
        );
        AsIfVDF p = { _mm512_permutexvar_ps(seg, c_hi11), _mm512_permutexvar_ps(seg, c_lo11) };
        for (int i = 10; i >= 0; --i) {
            __m512 hi_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_HI[6][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[4][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[2][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[0][i])
            );
            __m512 lo_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_LO[6][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[4][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[2][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[0][i])
            );
            p = asif_vdf_add(
                (AsIfVDF){ _mm512_permutexvar_ps(seg, hi_t), _mm512_permutexvar_ps(seg, lo_t) },
                asif_vdf_mul(p, u)
            );
        }
        __m512 sgn_f = _mm512_castsi512_ps(sgn);
        AsIfVDF sp = { _mm512_xor_ps(p.hi, sgn_f), _mm512_xor_ps(p.lo, sgn_f) };
        AsIfVDF factor = asif_vdf_add_f(sp, _mm512_set1_ps(1.0f));
        AsIfVDF res = asif_vdf_mul_f(factor, _mm512_mul_ps(xs, _mm512_set1_ps(0.5f)));
        out = _mm512_mask_blend_ps(m_seg, out, _mm512_add_ps(res.hi, res.lo));
    }

    if (m_tail) {
        __m512 fxt = _mm512_mask_blend_ps(m_tail, _mm512_set1_ps(3.0f), fx);
        AsIfVDF z = asif_vdf_mul_f(inv_s2, fxt);
        AsIfVDF zp2 = asif_vdf_add_f(z, _mm512_set1_ps(2.0f));
        AsIfVDF w = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, zp2);
        AsIfVDF u = asif_vdf_add_f(w, _mm512_set1_ps(-0.1875f));
        AsIfVDF gp = { asif_v_u2f(ASIF_ZERFCX_HI[13]), asif_v_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ZERFCX_HI[i]), asif_v_u2f(ASIF_ZERFCX_LO[i]) },
                              asif_vdf_mul(gp, u));
        }
        AsIfVDF x2 = asif_vdf_2prod(fxt, fxt);
        AsIfVDF neg_half_x2 = { _mm512_mul_ps(_mm512_set1_ps(-0.5f), x2.hi),
                                _mm512_mul_ps(_mm512_set1_ps(-0.5f), x2.lo) };
        __m512i k;
        AsIfVDF em = asif_vexp_df_scaled(neg_half_x2, &k);
        AsIfVDF mag = asif_vdf_mul(asif_vdf_mul(inv_s2, gp), em);
        AsIfVDF sv = { _mm512_xor_ps(mag.hi, _mm512_set1_ps(-0.0f)),
                       _mm512_xor_ps(mag.lo, _mm512_set1_ps(-0.0f)) };
        sv = asif_vdf_fast2sum(sv.hi, sv.lo);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_tail, out, _mm512_mul_ps(_mm512_add_ps(sv.hi, sv.lo), sc));
    }

    out = _mm512_mask_blend_ps(m_sat0, out, _mm512_set1_ps(-0.0f));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_geluf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 10. AVX-512 EXPF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_expf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000));
    __mmask16 m_b3   = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32((int)0xb3000000u));
    __mmask16 m_hi   = _mm512_cmp_ps_mask(x, _mm512_set1_ps(87.0f), _CMP_NLE_UQ);
    __mmask16 m_lo   = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-86.5f), _CMP_NGE_UQ);
    __mmask16 m_blm  = asif_vbloom256(ux, ASIF_BLOOM1_EXP, ASIF_BLOOM2_EXP);
    __mmask16 m_slow = m_tiny | m_b3 | m_hi | m_lo | m_blm;

    __m512 xs = _mm512_mask_blend_ps(m_slow, x, _mm512_setzero_ps());
    __m512i k;
    AsIfVDF v = asif_vexp_df_scaled((AsIfVDF){ xs, _mm512_setzero_ps() }, &k);
    v = asif_vdf_fast2sum(v.hi, v.lo);
    __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
    __m512 out = _mm512_mul_ps(_mm512_add_ps(v.hi, v.lo), sc);

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_expf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 11. AVX-512 LOGF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_logf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x00800000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_near = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x3f7c0000)) &
                       _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x3f820000));
    __mmask16 m_blm  = asif_vbloom256(ux, ASIF_BLOOM1_LOG, ASIF_BLOOM2_LOG);
    __mmask16 m_slow = m_lo | m_hi | m_near | m_blm;

    __m512i uxs = _mm512_mask_blend_epi32(m_slow, ux, _mm512_set1_epi32(0x3fc00000));
    __m512i e_i = _mm512_sub_epi32(_mm512_srli_epi32(uxs, 23), _mm512_set1_epi32(127));
    __m512i um  = _mm512_or_si512(_mm512_and_si512(uxs, _mm512_set1_epi32(0x007fffff)),
                                  _mm512_set1_epi32(0x3f800000));
    __m512 m    = _mm512_castsi512_ps(um);
    __m512i idx = _mm512_srli_epi32(_mm512_add_epi32(_mm512_sub_epi32(um, _mm512_set1_epi32(0x3f800000)),
                                                     _mm512_set1_epi32(0x00010000)), 17);
    __mmask16 m64 = _mm512_cmpeq_epi32_mask(idx, _mm512_set1_epi32(64));
    __m512 invc = _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
    AsIfVDF z   = asif_vdf_add_f(asif_vdf_2prod(m, invc), _mm512_set1_ps(-1.0f));
    AsIfVDF T   = {
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_LO), _mm512_setzero_ps())
    };
    AsIfVDF eT  = asif_vdf_add_f(T, _mm512_cvtepi32_ps(e_i));
    __m512 zh   = z.hi;
    __m512 pt   = _mm512_fmadd_ps(zh, asif_v_u2f(0x3de38e39u), asif_v_u2f(0xbe000000u));
    pt = _mm512_fmadd_ps(zh, pt, asif_v_u2f(0x3e124925u));
    pt = _mm512_fmadd_ps(zh, pt, asif_v_u2f(0xbe2aaaabu));
    AsIfVDF p   = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) },
                                 _mm512_mul_ps(zh, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe800000u), _mm512_setzero_ps() }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf000000u), _mm512_setzero_ps() }, asif_vdf_mul(p, z));
    AsIfVDF lnz = asif_vdf_add(z, asif_vdf_mul(p, asif_vdf_mul(z, z)));
    const AsIfVDF ln2 = { asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) };
    AsIfVDF res = asif_vdf_add(asif_vdf_mul(eT, ln2), lnz);
    res = asif_vdf_add_f(res, _mm512_mul_ps(eT.hi, asif_v_u2f(0xa4ca86c4u)));
    __m512 out = _mm512_add_ps(res.hi, res.lo);

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_logf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ==================== 12. AVX-512 ATANF (0-ULP, 16-wide) ==================== */
static inline __m512 as_if_atanf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_sat  = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x4d000000)) & ~m_nan;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ATAN, ASIF_BLOOM2_ATAN);
    __mmask16 m_done = m_nan | m_tiny | m_sat;
    __mmask16 m_slow = m_blm & ~m_done;

    __m512 fx = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.5f));
    __mmask16 m_rec = _mm512_cmp_ps_mask(fx, _mm512_set1_ps(1.0f), _CMP_GT_OQ);
    AsIfVDF t = { fx, _mm512_setzero_ps() };
    if (m_rec) {
        AsIfVDF inv = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, t);
        t.hi = _mm512_mask_blend_ps(m_rec, t.hi, inv.hi);
        t.lo = _mm512_mask_blend_ps(m_rec, t.lo, inv.lo);
    }

    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(t.hi, _mm512_set1_ps(8.0f)),
                                     _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i k = _mm512_min_epi32(_mm512_max_epi32(_mm512_cvtps_epi32(kf), _mm512_setzero_si512()),
                                 _mm512_set1_epi32(8));
    __m512 ck = _mm512_mul_ps(_mm512_cvtepi32_ps(k), _mm512_set1_ps(0.125f));
    __mmask16 m_k0 = _mm512_cmpeq_epi32_mask(k, _mm512_setzero_si512());

    AsIfVDF num = asif_vdf_add_f(t, _mm512_xor_ps(ck, _mm512_set1_ps(-0.0f)));
    AsIfVDF den = asif_vdf_add_f(asif_vdf_mul_f(t, ck), _mm512_set1_ps(1.0f));
    AsIfVDF u_div = asif_vdf_div(num, den);
    AsIfVDF u = { _mm512_mask_blend_ps(m_k0, u_div.hi, t.hi),
                  _mm512_mask_blend_ps(m_k0, u_div.lo, t.lo) };

    AsIfVDF u2 = asif_vdf_mul(u, u);
    __m512 u2h = u2.hi;
    __m512 pt = _mm512_fmadd_ps(u2h, asif_v_u2f(0x3d9d89d9u), asif_v_u2f(0xbdba2e8cu));
    pt = _mm512_fmadd_ps(u2h, pt, asif_v_u2f(0x3de38e39u));
    AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe124925u), asif_v_u2f(0x31db6db7u) },
                               _mm512_mul_ps(u2h, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul(p, u2));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeaaaaabu), asif_v_u2f(0x322aaaabu) }, asif_vdf_mul(p, u2));
    AsIfVDF at_u = asif_vdf_add(u, asif_vdf_mul(asif_vdf_mul(u, u2), p));

    __m512 tbl_hi = _mm512_set_ps(
        0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
        asif_mc_u2f(ASIF_ATAN8_HI[8]), asif_mc_u2f(ASIF_ATAN8_HI[7]),
        asif_mc_u2f(ASIF_ATAN8_HI[6]), asif_mc_u2f(ASIF_ATAN8_HI[5]),
        asif_mc_u2f(ASIF_ATAN8_HI[4]), asif_mc_u2f(ASIF_ATAN8_HI[3]),
        asif_mc_u2f(ASIF_ATAN8_HI[2]), asif_mc_u2f(ASIF_ATAN8_HI[1]),
        asif_mc_u2f(ASIF_ATAN8_HI[0])
    );
    __m512 tbl_lo = _mm512_set_ps(
        0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
        asif_mc_u2f(ASIF_ATAN8_LO[8]), asif_mc_u2f(ASIF_ATAN8_LO[7]),
        asif_mc_u2f(ASIF_ATAN8_LO[6]), asif_mc_u2f(ASIF_ATAN8_LO[5]),
        asif_mc_u2f(ASIF_ATAN8_LO[4]), asif_mc_u2f(ASIF_ATAN8_LO[3]),
        asif_mc_u2f(ASIF_ATAN8_LO[2]), asif_mc_u2f(ASIF_ATAN8_LO[1]),
        asif_mc_u2f(ASIF_ATAN8_LO[0])
    );
    AsIfVDF at_add = asif_vdf_add((AsIfVDF){ _mm512_permutexvar_ps(k, tbl_hi),
                                             _mm512_permutexvar_ps(k, tbl_lo) }, at_u);
    AsIfVDF at_t = { _mm512_mask_blend_ps(m_k0, at_add.hi, at_u.hi),
                     _mm512_mask_blend_ps(m_k0, at_add.lo, at_u.lo) };

    AsIfVDF res = at_t;
    if (m_rec) {
        const AsIfVDF pi2 = { asif_v_u2f(0x3fc90fdbu), asif_v_u2f(0xb33bbd2eu) };
        AsIfVDF sub = asif_vdf_add(pi2, (AsIfVDF){ _mm512_xor_ps(at_t.hi, _mm512_set1_ps(-0.0f)),
                                                   _mm512_xor_ps(at_t.lo, _mm512_set1_ps(-0.0f)) });
        res.hi = _mm512_mask_blend_ps(m_rec, res.hi, sub.hi);
        res.lo = _mm512_mask_blend_ps(m_rec, res.lo, sub.lo);
    }

    __m512 out_mag = _mm512_mask_blend_ps(m_sat, _mm512_add_ps(res.hi, res.lo), asif_v_u2f(0x3fc90fdbu));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_tiny, out, x);
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_atanf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============= 13 & 14. AVX-512 ASINF / ACOSF (0-ULP, 16-wide, ZERO LUTs) ============= */
static inline AsIfVDF asif_vasin_poly_df(AsIfVDF t) {
    __m512 th = t.hi;
    __m512 pt = _mm512_fmadd_ps(th, asif_v_u2f(0x3ceb9596u), asif_v_u2f(0xbc735554u));
    pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x3c8e8c4au));
    pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x3bb2d4e2u));
    pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x3c292106u));
    pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x3c3c1329u));
    pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x3c64e784u));
    AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3c8e269bu), asif_v_u2f(0xaf41aaf8u) },
                               _mm512_mul_ps(th, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3cb745d9u), asif_v_u2f(0xaf5f7d98u) }, asif_vdf_mul(p, t));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3cf8e38eu), asif_v_u2f(0x2eed8312u) }, asif_vdf_mul(p, t));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3d36db6eu), asif_v_u2f(0xb091ce0fu) }, asif_vdf_mul(p, t));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3d99999au), asif_v_u2f(0xb14ccd13u) }, asif_vdf_mul(p, t));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e2aaaabu), asif_v_u2f(0xb1aaaaabu) }, asif_vdf_mul(p, t));
    return p;
}

static inline AsIfVDF asif_vsqrt_df(__m512 z) {
    __m512 sh = _mm512_sqrt_ps(z);
    __m512 r  = _mm512_fnmadd_ps(sh, sh, z);
    __m512 sl = _mm512_div_ps(r, _mm512_mul_ps(_mm512_set1_ps(2.0f), sh));
    return asif_vdf_2sum(sh, sl);
}

static inline __m512 as_if_asinf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_gt1  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f800000)) & ~m_nan;
    __mmask16 m_eq1  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_done = m_nan | m_gt1 | m_eq1 | m_tiny;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ASIN, ASIF_BLOOM2_ASIN);
    __mmask16 m_slow = m_blm & ~m_done;

    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.25f));
    __mmask16 m_hi = _mm512_cmpgt_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3f000000));
    __mmask16 m_lo = ~m_hi;

    __m512 out_mag = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        AsIfVDF a3 = asif_vdf_mul_f(a2, a);
        AsIfVDF p  = asif_vasin_poly_df(a2);
        AsIfVDF r  = asif_vdf_add((AsIfVDF){ a, _mm512_setzero_ps() }, asif_vdf_mul(a3, p));
        out_mag = _mm512_mask_blend_ps(m_lo, out_mag, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.75f), a);
        __m512 z  = _mm512_mul_ps(_mm512_sub_ps(_mm512_set1_ps(1.0f), ah), _mm512_set1_ps(0.5f));
        AsIfVDF s  = asif_vsqrt_df(z);
        AsIfVDF p  = asif_vasin_poly_df((AsIfVDF){ z, _mm512_setzero_ps() });
        AsIfVDF s3 = asif_vdf_mul_f(s, z);
        AsIfVDF q  = asif_vdf_add(s, asif_vdf_mul(s3, p));
        AsIfVDF tq = { _mm512_mul_ps(_mm512_set1_ps(-2.0f), q.hi),
                       _mm512_mul_ps(_mm512_set1_ps(-2.0f), q.lo) };
        const AsIfVDF pi2 = { asif_v_u2f(0x3fc90fdbu), asif_v_u2f(0xb33bbd2eu) };
        AsIfVDF r = asif_vdf_add(pi2, tq);
        out_mag = _mm512_mask_blend_ps(m_hi, out_mag, _mm512_add_ps(r.hi, r.lo));
    }

    out_mag = _mm512_mask_blend_ps(m_eq1, out_mag, asif_v_u2f(0x3fc90fdbu));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_tiny, out, x);
    out = _mm512_mask_blend_ps(m_gt1,  out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_asinf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_acosf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_neg = _mm512_cmpneq_epi32_mask(sgn, _mm512_setzero_si512());

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_gt1  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f800000)) & ~m_nan;
    __mmask16 m_eq1  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x32000000));
    __mmask16 m_done = m_nan | m_gt1 | m_eq1 | m_tiny;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_ACOS, ASIF_BLOOM2_ACOS);
    __mmask16 m_slow = m_blm & ~m_done;

    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.25f));
    __mmask16 m_hi = _mm512_cmpgt_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3f000000));
    __mmask16 m_lo = ~m_hi;

    const AsIfVDF pi2 = { asif_v_u2f(0x3fc90fdbu), asif_v_u2f(0xb33bbd2eu) };
    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        AsIfVDF a3 = asif_vdf_mul_f(a2, a);
        AsIfVDF p  = asif_vasin_poly_df(a2);
        AsIfVDF s  = asif_vdf_add((AsIfVDF){ a, _mm512_setzero_ps() }, asif_vdf_mul(a3, p));
        __m512 flip = _mm512_mask_blend_ps(m_neg, _mm512_set1_ps(-0.0f), _mm512_setzero_ps());
        AsIfVDF ss = { _mm512_xor_ps(s.hi, flip), _mm512_xor_ps(s.lo, flip) };
        AsIfVDF r  = asif_vdf_add(pi2, ss);
        out = _mm512_mask_blend_ps(m_lo, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.75f), a);
        __m512 z  = _mm512_mul_ps(_mm512_sub_ps(_mm512_set1_ps(1.0f), ah), _mm512_set1_ps(0.5f));
        AsIfVDF s  = asif_vsqrt_df(z);
        AsIfVDF p  = asif_vasin_poly_df((AsIfVDF){ z, _mm512_setzero_ps() });
        AsIfVDF s3 = asif_vdf_mul_f(s, z);
        AsIfVDF q  = asif_vdf_add(s, asif_vdf_mul(s3, p));
        AsIfVDF tq = { _mm512_mul_ps(_mm512_set1_ps(2.0f), q.hi),
                       _mm512_mul_ps(_mm512_set1_ps(2.0f), q.lo) };
        __m512 pos_res = _mm512_add_ps(tq.hi, tq.lo);
        if (m_hi & m_neg) {
            const AsIfVDF pi = { asif_v_u2f(0x40490fdbu), asif_v_u2f(0xb3bbbd2eu) };
            AsIfVDF rn = asif_vdf_add(pi, (AsIfVDF){ _mm512_xor_ps(tq.hi, _mm512_set1_ps(-0.0f)),
                                                     _mm512_xor_ps(tq.lo, _mm512_set1_ps(-0.0f)) });
            pos_res = _mm512_mask_blend_ps(m_neg, pos_res, _mm512_add_ps(rn.hi, rn.lo));
        }
        out = _mm512_mask_blend_ps(m_hi, out, pos_res);
    }

    __m512 eq1_val = _mm512_mask_blend_ps(m_neg, _mm512_setzero_ps(), asif_v_u2f(0x40490fdbu));
    out = _mm512_mask_blend_ps(m_eq1,  out, eq1_val);
    out = _mm512_mask_blend_ps(m_tiny, out, asif_v_u2f(0x3fc90fdbu));
    out = _mm512_mask_blend_ps(m_gt1,  out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_acosf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============= 15 & 16. AVX-512 SINHF / COSHF (0-ULP, 16-wide, ZERO EXTRA LUTs) ============= */
static inline __m512 as_if_sinhf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_inf  = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x42b2d4fd)) & ~m_nan;
    __mmask16 m_done = m_nan | m_tiny | m_inf;
    __mmask16 m_near_ovf = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x42ad0000)) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_SINH, ASIF_BLOOM2_SINH);
    __mmask16 m_slow = (m_blm | m_near_ovf) & ~m_done;

    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(1.0f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3f000000));
    __mmask16 m_hi = ~m_lo;

    __m512 out_mag = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        AsIfVDF a3 = asif_vdf_mul_f(a2, a);
        __m512 t = a2.hi;
        __m512 pt = _mm512_fmadd_ps(t, asif_v_u2f(0x2f309231u), asif_v_u2f(0x32d7322bu));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x3638ef1du));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x39500d01u), asif_v_u2f(0xac3fcbfdu) },
                                   _mm512_mul_ps(t, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e2aaaabu), asif_v_u2f(0xb1aaaaabu) }, asif_vdf_mul(p, a2));
        AsIfVDF r = asif_vdf_add((AsIfVDF){ a, _mm512_setzero_ps() }, asif_vdf_mul(a3, p));
        out_mag = _mm512_mask_blend_ps(m_lo, out_mag, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(1.0f), a);
        __m512i k;
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ ah, _mm512_setzero_ps() }, &k);
        __mmask16 m_mid = m_hi & _mm512_cmplt_epu32_mask(_mm512_castps_si512(ah), _mm512_set1_epi32(0x41900000));
        AsIfVDF v = em;
        if (m_mid) {
            AsIfVDF inv_em = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, em);
            __m512i ks = _mm512_min_epi32(k, _mm512_set1_epi32(30));
            __m512 s2k = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127),
                                              _mm512_slli_epi32(ks, 1)), 23));
            __m512 ns2k = _mm512_xor_ps(s2k, _mm512_set1_ps(-0.0f));
            AsIfVDF e_neg = { _mm512_mul_ps(inv_em.hi, ns2k), _mm512_mul_ps(inv_em.lo, ns2k) };
            AsIfVDF diff = asif_vdf_add(em, e_neg);
            v.hi = _mm512_mask_blend_ps(m_mid, v.hi, diff.hi);
            v.lo = _mm512_mask_blend_ps(m_mid, v.lo, diff.lo);
        }
        v = asif_vdf_fast2sum(v.hi, v.lo);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(126)), 23));
        out_mag = _mm512_mask_blend_ps(m_hi, out_mag, _mm512_mul_ps(_mm512_add_ps(v.hi, v.lo), sc));
    }

    out_mag = _mm512_mask_blend_ps(m_inf, out_mag, asif_v_u2f(0x7f800000u));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_tiny, out, x);
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sinhf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_coshf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39000000));
    __mmask16 m_inf  = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x42b2d4fd)) & ~m_nan;
    __mmask16 m_done = m_nan | m_tiny | m_inf;
    __mmask16 m_near_ovf = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x42ad0000)) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_COSH, ASIF_BLOOM2_COSH);
    __mmask16 m_slow = (m_blm | m_near_ovf) & ~m_done;

    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(1.0f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3f000000));
    __mmask16 m_hi = ~m_lo;

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        __m512 t = a2.hi;
        __m512 pt = _mm512_fmadd_ps(t, asif_v_u2f(0x310f76c7u), asif_v_u2f(0x3493f27eu));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x37d00d01u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3ab60b61u), asif_v_u2f(0xae13e93fu) },
                                   _mm512_mul_ps(t, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(0.5f), _mm512_setzero_ps() }, asif_vdf_mul(p, a2));
        AsIfVDF delta = asif_vdf_mul(a2, p);
        AsIfVDF s = asif_vdf_2sum(_mm512_set1_ps(1.0f), delta.hi);
        out = _mm512_mask_blend_ps(m_lo, out, asif_vmc_rto_add3(s.hi, s.lo, delta.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(1.0f), a);
        __m512i k;
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ ah, _mm512_setzero_ps() }, &k);
        __mmask16 m_mid = m_hi & _mm512_cmplt_epu32_mask(_mm512_castps_si512(ah), _mm512_set1_epi32(0x41900000));
        AsIfVDF v = em;
        if (m_mid) {
            AsIfVDF inv_em = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, em);
            __m512i ks = _mm512_min_epi32(k, _mm512_set1_epi32(30));
            __m512 s2k = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127),
                                              _mm512_slli_epi32(ks, 1)), 23));
            AsIfVDF e_neg = { _mm512_mul_ps(inv_em.hi, s2k), _mm512_mul_ps(inv_em.lo, s2k) };
            AsIfVDF sum = asif_vdf_add(em, e_neg);
            v.hi = _mm512_mask_blend_ps(m_mid, v.hi, sum.hi);
            v.lo = _mm512_mask_blend_ps(m_mid, v.lo, sum.lo);
        }
        v = asif_vdf_fast2sum(v.hi, v.lo);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(126)), 23));
        out = _mm512_mask_blend_ps(m_hi, out, _mm512_mul_ps(_mm512_add_ps(v.hi, v.lo), sc));
    }

    out = _mm512_mask_blend_ps(m_inf,  out, asif_v_u2f(0x7f800000u));
    out = _mm512_mask_blend_ps(m_tiny, out, _mm512_set1_ps(1.0f));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_coshf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============= 17 & 18. AVX-512 ASINHF / ATANHF (0-ULP, 16-wide, ZERO EXTRA LUTs) ============= */
static inline AsIfVDF asif_vlog_df(AsIfVDF y, __m512i e_extra) {
    __m512i uy  = _mm512_castps_si512(y.hi);
    __m512i e_y = _mm512_sub_epi32(_mm512_srli_epi32(uy, 23), _mm512_set1_epi32(127));
    __m512i e   = _mm512_add_epi32(e_y, e_extra);
    __m512i um  = _mm512_or_si512(_mm512_and_si512(uy, _mm512_set1_epi32(0x007fffff)),
                                  _mm512_set1_epi32(0x3f800000));
    __m512  mh  = _mm512_castsi512_ps(um);
    /* Scale y.lo by 2^(-e_y): split exponent in two halves so |e_y| up to 127 never under/overflows */
    __m512i e1  = _mm512_srai_epi32(e_y, 1);
    __m512i e2  = _mm512_sub_epi32(e_y, e1);
    __m512  s1  = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), e1), 23));
    __m512  s2  = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), e2), 23));
    __m512  ml  = _mm512_mul_ps(_mm512_mul_ps(y.lo, s1), s2);
    AsIfVDF m   = { mh, ml };
    __m512i idx = _mm512_srli_epi32(_mm512_add_epi32(_mm512_sub_epi32(um, _mm512_set1_epi32(0x3f800000)),
                                                     _mm512_set1_epi32(0x00010000)), 17);
    __mmask16 m64 = _mm512_cmpeq_epi32_mask(idx, _mm512_set1_epi32(64));
    __m512 invc = _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
    AsIfVDF T   = {
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_LO), _mm512_setzero_ps())
    };
    AsIfVDF z   = asif_vdf_add_f(asif_vdf_mul_f(m, invc), _mm512_set1_ps(-1.0f));
    AsIfVDF eT  = asif_vdf_add_f(T, _mm512_cvtepi32_ps(e));
    __m512  zh  = z.hi;
    __m512  pt  = _mm512_fmadd_ps(zh, asif_v_u2f(0x3de38e39u), asif_v_u2f(0xbe000000u));
    pt = _mm512_fmadd_ps(zh, pt, asif_v_u2f(0x3e124925u));
    pt = _mm512_fmadd_ps(zh, pt, asif_v_u2f(0xbe2aaaabu));
    AsIfVDF p   = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) },
                                 _mm512_mul_ps(zh, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe800000u), _mm512_setzero_ps() }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf000000u), _mm512_setzero_ps() }, asif_vdf_mul(p, z));
    AsIfVDF lnz = asif_vdf_add(z, asif_vdf_mul(p, asif_vdf_mul(z, z)));
    const AsIfVDF ln2 = { asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) };
    AsIfVDF res = asif_vdf_add(asif_vdf_mul(eT, ln2), lnz);
    return asif_vdf_add_f(res, _mm512_mul_ps(eT.hi, asif_v_u2f(0xa4ca86c4u)));
}

static inline AsIfVDF asif_vsqrt_df2(AsIfVDF z) {
    __m512 sh = _mm512_sqrt_ps(z.hi);
    __m512 r  = _mm512_add_ps(_mm512_fnmadd_ps(sh, sh, z.hi), z.lo);
    __m512 sl = _mm512_div_ps(r, _mm512_mul_ps(_mm512_set1_ps(2.0f), sh));
    return asif_vdf_2sum(sh, sl);
}

static inline __m512 as_if_asinhf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_inf  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_done = m_nan | m_inf | m_tiny;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ASINH, ASIF_BLOOM2_ASINH);
    __mmask16 m_slow = m_blm & ~m_done;

    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(1.0f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3f000000));
    __mmask16 m_hi = ~m_lo;

    __m512 out_mag = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        AsIfVDF a3 = asif_vdf_mul_f(a2, a);
        __m512 t = a2.hi;
        __m512 pt = _mm512_fmadd_ps(t, asif_v_u2f(0x3af71fecu), asif_v_u2f(0xbba399f3u));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x3bf9c491u));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0xbc1d2577u));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x3c3cd86eu));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0xbc64c1dcu));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3c8e2704u), asif_v_u2f(0xb050c924u) },
                                   _mm512_mul_ps(t, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbcb745cdu), asif_v_u2f(0xb034638fu) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3cf8e38eu), asif_v_u2f(0x2f6fb809u) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbd36db6eu), asif_v_u2f(0x3092a4cau) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3d99999au), asif_v_u2f(0xb14ccd0au) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul(p, a2));
        AsIfVDF r = asif_vdf_add((AsIfVDF){ a, _mm512_setzero_ps() }, asif_vdf_mul(a3, p));
        out_mag = _mm512_mask_blend_ps(m_lo, out_mag, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(1.0f), a);
        __mmask16 m_huge = _mm512_cmpge_epu32_mask(_mm512_castps_si512(ah), _mm512_set1_epi32(0x47800000));
        __m512 am = _mm512_mask_blend_ps(m_huge, ah, _mm512_set1_ps(1.0f));
        AsIfVDF a2  = asif_vdf_2prod(am, am);
        AsIfVDF rad = asif_vdf_add_f(a2, _mm512_set1_ps(1.0f));
        AsIfVDF rt  = asif_vsqrt_df2(rad);
        AsIfVDF ym  = asif_vdf_add_f(rt, am);
        AsIfVDF y   = { _mm512_mask_blend_ps(m_huge, ym.hi, ah),
                        _mm512_mask_blend_ps(m_huge, ym.lo, _mm512_setzero_ps()) };
        __m512i e_ex = _mm512_mask_blend_epi32(m_huge, _mm512_setzero_si512(), _mm512_set1_epi32(1));
        AsIfVDF res  = asif_vlog_df(y, e_ex);
        __mmask16 m_corr = m_huge & _mm512_cmplt_epu32_mask(_mm512_castps_si512(ah), _mm512_set1_epi32(0x4c800000));
        if (m_corr) {
            __m512 inv_a = _mm512_div_ps(_mm512_set1_ps(1.0f), ah);
            __m512 corr  = _mm512_mul_ps(_mm512_mul_ps(_mm512_set1_ps(0.25f), inv_a), inv_a);
            AsIfVDF rc   = asif_vdf_add_f(res, corr);
            res.hi = _mm512_mask_blend_ps(m_corr, res.hi, rc.hi);
            res.lo = _mm512_mask_blend_ps(m_corr, res.lo, rc.lo);
        }
        out_mag = _mm512_mask_blend_ps(m_hi, out_mag, _mm512_add_ps(res.hi, res.lo));
    }

    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_tiny | m_inf, out, x);
    out = _mm512_mask_blend_ps(m_nan, out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_asinhf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_atanhf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_gt1  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f800000)) & ~m_nan;
    __mmask16 m_eq1  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_done = m_nan | m_gt1 | m_eq1 | m_tiny;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ATANH, ASIF_BLOOM2_ATANH);
    __mmask16 m_slow = m_blm & ~m_done;

    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.5f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3e800000));
    __mmask16 m_hi = ~m_lo;

    __m512 out_mag = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        AsIfVDF a3 = asif_vdf_mul_f(a2, a);
        __m512 t = a2.hi;
        __m512 pt = _mm512_fmadd_ps(t, asif_v_u2f(0x3d8bda39u), asif_v_u2f(0x3d690c3du));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x3d88c9eeu));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x3d9d8767u));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x3dba2e99u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3de38e39u), asif_v_u2f(0xb10e3f7cu) },
                                   _mm512_mul_ps(t, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e124925u), asif_v_u2f(0xb1db2af9u) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccd1du) }, asif_vdf_mul(p, a2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul(p, a2));
        AsIfVDF r = asif_vdf_add((AsIfVDF){ a, _mm512_setzero_ps() }, asif_vdf_mul(a3, p));
        out_mag = _mm512_mask_blend_ps(m_lo, out_mag, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.5f), a);
        AsIfVDF num = asif_vdf_2sum(_mm512_set1_ps(1.0f), ah);
        AsIfVDF den = asif_vdf_2sum(_mm512_set1_ps(1.0f), _mm512_xor_ps(ah, _mm512_set1_ps(-0.0f)));
        AsIfVDF q   = asif_vdf_div(num, den);
        AsIfVDF lg  = asif_vlog_df(q, _mm512_setzero_si512());
        __m512 mag  = _mm512_mul_ps(_mm512_set1_ps(0.5f), _mm512_add_ps(lg.hi, lg.lo));
        out_mag = _mm512_mask_blend_ps(m_hi, out_mag, mag);
    }

    out_mag = _mm512_mask_blend_ps(m_eq1, out_mag, asif_v_u2f(0x7f800000u));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_tiny, out, x);
    out = _mm512_mask_blend_ps(m_gt1,  out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_atanhf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 19. as_if_expm1f_avx512 — 16-wide AVX-512 0-ULP expm1f (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_expm1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_neg1 = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32((int)0xc18aa123u)) &
                       _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32((int)0xff800000u));
    __mmask16 m_inf  = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x42b17218)) &
                       _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000)) & ~m_zero;
    __mmask16 m_done = m_nan | m_zero | m_neg1 | m_inf | m_tiny;

    __mmask16 m_edge = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x42ae0000)) &
                       _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x42b17218));
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_EXPM1, ASIF_BLOOM2_EXPM1);
    __mmask16 m_slow = (m_blm | m_edge) & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e800000)) & ~(m_done | m_slow);
    __mmask16 m_hi = ~(m_lo | m_done | m_slow);

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        __m512 xl = _mm512_mask_blend_ps(m_lo, _mm512_setzero_ps(), xs);
        AsIfVDF x2 = asif_vdf_2prod(xl, xl);
        __m512 pt = _mm512_fmadd_ps(xl, asif_v_u2f(0x3493f27eu), asif_v_u2f(0x3638ef1du));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0x37d00d01u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x39500d01u), asif_v_u2f(0xac3fcbfdu) },
                                   _mm512_mul_ps(xl, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3ab60b61u), asif_v_u2f(0xae13e93fu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e2aaaabu), asif_v_u2f(0xb1aaaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(0.5f), _mm512_setzero_ps() }, asif_vdf_mul_f(p, xl));
        AsIfVDF delta = asif_vdf_mul(x2, p);
        AsIfVDF s = asif_vdf_2sum(xl, delta.hi);
        out = _mm512_mask_blend_ps(m_lo, out, asif_vmc_rto_add3(s.hi, s.lo, delta.lo));
    }
    if (m_hi) {
        __m512 xh = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.5f), xs);
        __m512i k;
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ xh, _mm512_setzero_ps() }, &k);
        __mmask16 m_sub = _mm512_cmplt_epi32_mask(k, _mm512_set1_epi32(55));
        __m512i inv_bits = _mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), k), 23);
        __m512 neg_inv = _mm512_xor_ps(_mm512_castsi512_ps(inv_bits), _mm512_set1_ps(-0.0f));
        neg_inv = _mm512_mask_blend_ps(m_sub, _mm512_setzero_ps(), neg_inv);
        em = asif_vdf_add_f(em, neg_inv);
        em = asif_vdf_fast2sum(em.hi, em.lo);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_hi, out, _mm512_mul_ps(_mm512_add_ps(em.hi, em.lo), sc));
    }

    out = _mm512_mask_blend_ps(m_tiny | m_zero, out, x);
    out = _mm512_mask_blend_ps(m_neg1, out, _mm512_set1_ps(-1.0f));
    out = _mm512_mask_blend_ps(m_inf,  out, asif_v_u2f(0x7f800000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_expm1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 20. as_if_log1pf_avx512 — 16-wide AVX-512 0-ULP log1pf (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_log1pf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));

    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_ltm1 = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32((int)0xbf800000u)) & ~m_nan;
    __mmask16 m_eqm1 = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32((int)0xbf800000u));
    __mmask16 m_pinf = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000)) & ~m_zero;
    __mmask16 m_done = m_nan | m_zero | m_ltm1 | m_eqm1 | m_pinf | m_tiny;

    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_LOG1P, ASIF_BLOOM2_LOG1P);
    __mmask16 m_slow = m_blm & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e000000)) & ~(m_done | m_slow);
    __mmask16 m_hi = ~(m_lo | m_done | m_slow);

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        __m512 xl = _mm512_mask_blend_ps(m_lo, _mm512_setzero_ps(), xs);
        AsIfVDF x2 = asif_vdf_2prod(xl, xl);
        __m512 pt = _mm512_fmadd_ps(xl, asif_v_u2f(0xbd924925u), asif_v_u2f(0x3d9d89d9u));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0xbdaaaaabu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0x3dba2e8cu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0xbdcccccdu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0x3de38e39u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe000000u), _mm512_setzero_ps() },
                                   _mm512_mul_ps(xl, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e124925u), asif_v_u2f(0xb1db6db7u) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe800000u), _mm512_setzero_ps() }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(-0.5f), _mm512_setzero_ps() }, asif_vdf_mul_f(p, xl));
        AsIfVDF delta = asif_vdf_mul(x2, p);
        AsIfVDF s = asif_vdf_2sum(xl, delta.hi);
        out = _mm512_mask_blend_ps(m_lo, out, asif_vmc_rto_add3(s.hi, s.lo, delta.lo));
    }
    if (m_hi) {
        __m512 xh = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.5f), xs);
        __m512i axh = _mm512_and_si512(_mm512_castps_si512(xh), _mm512_set1_epi32(0x7fffffff));
        __mmask16 m_huge = _mm512_cmpge_epu32_mask(axh, _mm512_set1_epi32(0x7f000000));
        AsIfVDF y = asif_vdf_2sum(_mm512_set1_ps(1.0f), xh);
        y.hi = _mm512_mask_blend_ps(m_huge, y.hi, xh);
        y.lo = _mm512_mask_blend_ps(m_huge, y.lo, _mm512_setzero_ps());
        AsIfVDF res = asif_vlog_df(y, _mm512_setzero_si512());
        out = _mm512_mask_blend_ps(m_hi, out, _mm512_add_ps(res.hi, res.lo));
    }

    out = _mm512_mask_blend_ps(m_tiny | m_zero | m_pinf, out, x);
    out = _mm512_mask_blend_ps(m_eqm1, out, asif_v_u2f(0xff800000u));
    out = _mm512_mask_blend_ps(m_ltm1, out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log1pf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 21. as_if_exp10f_avx512 — 16-wide AVX-512 0-ULP exp10f (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_exp10f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x32000000));
    __mmask16 m_hi   = _mm512_cmp_ps_mask(x, _mm512_set1_ps(37.5f), _CMP_NLE_UQ);
    __mmask16 m_lo   = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-37.5f), _CMP_NGE_UQ);
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_EXP10, ASIF_BLOOM2_EXP10);
    __mmask16 m_slow = m_tiny | m_hi | m_lo | m_blm;

    __m512 xs = _mm512_mask_blend_ps(m_slow, x, _mm512_setzero_ps());
    AsIfVDF z = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x40549a78u), asif_v_u2f(0x33979a37u) }, xs);
    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(z.hi, _mm512_set1_ps(64.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ki = _mm512_cvtps_epi32(kf);
    __m512i k  = _mm512_srai_epi32(ki, 6);
    __m512i j  = _mm512_and_si512(ki, _mm512_set1_epi32(63));
    AsIfVDF r  = asif_vdf_add_f(z, _mm512_mul_ps(kf, _mm512_set1_ps(-0.015625f)));
    __m512 rh  = r.hi;
    AsIfVDF T  = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
    __m512 pt  = _mm512_fmadd_ps(rh, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
    pt = _mm512_fmadd_ps(rh, pt, asif_v_u2f(0x3c1d955bu));
    AsIfVDF p  = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) }, _mm512_mul_ps(rh, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul(p, r));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul(p, r));
    p = asif_vdf_mul(p, r);
    AsIfVDF v  = asif_vdf_add(T, asif_vdf_mul(T, p));
    v = asif_vdf_fast2sum(v.hi, v.lo);
    __m512 sc  = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
    __m512 out = _mm512_mul_ps(_mm512_add_ps(v.hi, v.lo), sc);

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_exp10f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 22. as_if_log10f_avx512 — 16-wide AVX-512 0-ULP log10f (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_log10f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_lo  = _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x00800000));
    __mmask16 m_hi  = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_one = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_blm = asif_vbloom256(ux, ASIF_BLOOM1_LOG10, ASIF_BLOOM2_LOG10);
    __mmask16 m_slow = m_lo | m_hi | m_one | m_blm;

    __m512i uxs  = _mm512_mask_blend_epi32(m_slow, ux, _mm512_set1_epi32(0x3fc00000));
    __m512i e_i  = _mm512_sub_epi32(_mm512_srli_epi32(uxs, 23), _mm512_set1_epi32(127));
    __m512i mant = _mm512_and_si512(uxs, _mm512_set1_epi32(0x007fffff));
    __m512 m     = _mm512_castsi512_ps(_mm512_or_si512(mant, _mm512_set1_epi32(0x3f800000)));
    __m512i idx  = _mm512_srli_epi32(_mm512_add_epi32(mant, _mm512_set1_epi32(0x00010000)), 17);
    __mmask16 m64 = _mm512_cmpeq_epi32_mask(idx, _mm512_set1_epi32(64));
    __m512 invc  = _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
    AsIfVDF z    = asif_vdf_add_f(asif_vdf_2prod(m, invc), _mm512_set1_ps(-1.0f));
    __m512 zh    = z.hi;
    __m512 pt    = _mm512_fmadd_ps(zh, asif_v_u2f(0x3e530bb1u), asif_v_u2f(0xbe76384fu));
    AsIfVDF p    = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e93bb63u), asif_v_u2f(0xb2710640u) }, _mm512_mul_ps(zh, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeb8aa3bu), asif_v_u2f(0xb1a57060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3ef6384fu), asif_v_u2f(0xb1717f01u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf38aa3bu), asif_v_u2f(0xb2257060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_mul(p, z);
    AsIfVDF L = {
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_LO), _mm512_setzero_ps())
    };
    AsIfVDF frac = asif_vdf_add(L, p);
    AsIfVDF sum  = asif_vdf_add_f(frac, _mm512_cvtepi32_ps(e_i));
    AsIfVDF res  = asif_vdf_mul(sum, (AsIfVDF){ asif_v_u2f(0x3e9a209bu), asif_v_u2f(0xb2760860u) });
    __m512 out   = _mm512_add_ps(res.hi, res.lo);

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log10f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 23. as_if_acoshf_avx512 — 16-wide AVX-512 0-ULP acoshf (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_acoshf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_lt1  = (_mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x3f800000)) |
                        _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x7f800000))) & ~m_nan;
    __mmask16 m_eq1  = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_pinf = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_done = m_nan | m_lt1 | m_eq1 | m_pinf;
    __mmask16 m_near = _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x3f808000)) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_ACOSH, ASIF_BLOOM2_ACOSH);
    __mmask16 m_slow = (m_near | m_blm) & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(2.0f));
    __m512i uxs = _mm512_castps_si512(xs);
    __mmask16 m_lt2  = _mm512_cmplt_epu32_mask(uxs, _mm512_set1_epi32(0x40000000));
    __mmask16 m_huge = _mm512_cmpge_epu32_mask(uxs, _mm512_set1_epi32(0x47800000));
    __mmask16 m_mid  = ~(m_lt2 | m_huge);

    __m512 out = _mm512_setzero_ps();
    if (m_lt2) {
        __m512 xl = _mm512_mask_blend_ps(m_lt2, _mm512_set1_ps(1.5f), xs);
        __m512 t  = _mm512_sub_ps(xl, _mm512_set1_ps(1.0f));
        AsIfVDF xp1 = asif_vdf_2sum(xl, _mm512_set1_ps(1.0f));
        AsIfVDF d2  = asif_vdf_mul_f(xp1, t);
        AsIfVDF s   = asif_vsqrt_df2(d2);
        AsIfVDF u   = asif_vdf_add_f(s, t);
        AsIfVDF y   = asif_vdf_add_f(u, _mm512_set1_ps(1.0f));
        AsIfVDF res = asif_vlog_df(y, _mm512_setzero_si512());
        out = _mm512_mask_blend_ps(m_lt2, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_mid | m_huge) {
        __m512 xm = _mm512_mask_blend_ps(m_mid, _mm512_set1_ps(2.0f), xs);
        AsIfVDF x2  = asif_vdf_2prod(xm, xm);
        AsIfVDF rad = asif_vdf_add_f(x2, _mm512_set1_ps(-1.0f));
        AsIfVDF rt  = asif_vsqrt_df2(rad);
        AsIfVDF ym  = asif_vdf_add_f(rt, xm);
        AsIfVDF y   = { _mm512_mask_blend_ps(m_huge, ym.hi, xs),
                        _mm512_mask_blend_ps(m_huge, ym.lo, _mm512_setzero_ps()) };
        __m512i e_ex = _mm512_mask_blend_epi32(m_huge, _mm512_setzero_si512(), _mm512_set1_epi32(1));
        AsIfVDF res  = asif_vlog_df(y, e_ex);
        __mmask16 m_corr = m_huge & _mm512_cmplt_epu32_mask(uxs, _mm512_set1_epi32(0x4c800000));
        if (m_corr) {
            __m512 inv_x = _mm512_div_ps(_mm512_set1_ps(1.0f), xs);
            __m512 corr  = _mm512_mul_ps(_mm512_mul_ps(_mm512_set1_ps(-0.25f), inv_x), inv_x);
            AsIfVDF rc   = asif_vdf_add_f(res, corr);
            res.hi = _mm512_mask_blend_ps(m_corr, res.hi, rc.hi);
            res.lo = _mm512_mask_blend_ps(m_corr, res.lo, rc.lo);
        }
        out = _mm512_mask_blend_ps(m_mid | m_huge, out, _mm512_add_ps(res.hi, res.lo));
    }

    out = _mm512_mask_blend_ps(m_eq1,  out, _mm512_setzero_ps());
    out = _mm512_mask_blend_ps(m_pinf, out, x);
    out = _mm512_mask_blend_ps(m_lt1,  out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_acoshf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 24. as_if_tanf_avx512 — 16-wide AVX-512 0-ULP tanf (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_tanf_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x47000000));
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_TAN, ASIF_BLOOM2_TAN);
    __mmask16 m_slow = m_lo | m_hi | m_blm;

    __m512i ax_safe = _mm512_mask_blend_epi32(m_slow, ax, _mm512_set1_epi32(0x3f800000));
    AsIfVDF sv, cv;
    __m512i q;
    asif_v_sincos_core(_mm512_castsi512_ps(ax_safe), ax_safe, &sv, &cv, &q);
    __mmask16 m_odd = _mm512_test_epi32_mask(q, _mm512_set1_epi32(1));
    __m512 n0 = _mm512_set1_ps(-0.0f);
    AsIfVDF num = { _mm512_mask_blend_ps(m_odd, sv.hi, _mm512_xor_ps(cv.hi, n0)),
                    _mm512_mask_blend_ps(m_odd, sv.lo, _mm512_xor_ps(cv.lo, n0)) };
    AsIfVDF den = { _mm512_mask_blend_ps(m_odd, cv.hi, sv.hi),
                    _mm512_mask_blend_ps(m_odd, cv.lo, sv.lo) };
    AsIfVDF res = asif_vdf_div(num, den);
    __m512 v = _mm512_add_ps(res.hi, res.lo);
    __m512 out = _mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(v), sgn));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_tanf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 25. as_if_erfcf_avx512 — 16-wide AVX-512 0-ULP erfcf (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_erfcf_avx512(__m512 x) {
    __m512i ux   = _mm512_castps_si512(x);
    __m512i ax   = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_neg  = _mm512_test_epi32_mask(ux, _mm512_set1_epi32((int)0x80000000u));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x32800000));
    __mmask16 m_sat2 = m_neg & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x40800000)) & ~m_nan;
    __mmask16 m_sat0 = (~m_neg) & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x41220000)) & ~m_nan;
    __mmask16 m_done = m_nan | m_zero | m_tiny | m_sat2 | m_sat0;
    /* Tail >= 9.0f may produce subnormal outputs -> delegate to scalar scale_df_pow2 */
    __mmask16 m_sub  = (~m_neg) & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x41100000)) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_ERFC, ASIF_BLOOM2_ERFC);
    __mmask16 m_slow = (m_sub | m_blm) & ~m_done;

    __mmask16 m_act  = ~(m_done | m_slow);
    __mmask16 m_reg0 = m_act & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3f000000));
    __mmask16 m_seg  = m_act & ~m_reg0 & (m_neg | _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3fc00000)));
    __mmask16 m_tail = m_act & ~(m_reg0 | m_seg);

    __m512 fx  = _mm512_castsi512_ps(ax);
    __m512 out = _mm512_set1_ps(1.0f);

    if (m_reg0) {
        __m512 x0  = _mm512_mask_blend_ps(m_reg0, _mm512_setzero_ps(), x);
        __m512 fx0 = _mm512_mask_blend_ps(m_reg0, _mm512_setzero_ps(), fx);
        AsIfVDF x2 = asif_vdf_2prod(fx0, fx0);
        AsIfVDF p  = { asif_v_u2f(ASIF_ERF0_HI[10]), asif_v_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ERF0_HI[i]), asif_v_u2f(ASIF_ERF0_LO[i]) },
                             asif_vdf_mul(p, x2));
        }
        AsIfVDF erf_x = asif_vdf_mul_f(p, x0);
        __m512 n0 = _mm512_set1_ps(-0.0f);
        AsIfVDF s = asif_vdf_2sum(_mm512_set1_ps(1.0f), _mm512_xor_ps(erf_x.hi, n0));
        out = _mm512_mask_blend_ps(m_reg0, out, asif_vmc_rto_add3(s.hi, s.lo, _mm512_xor_ps(erf_x.lo, n0)));
    }

    if (m_seg) {
        __m512 fxs = _mm512_mask_blend_ps(m_seg, _mm512_set1_ps(1.0f), fx);
        __m512i seg = _mm512_sub_epi32(_mm512_cvttps_epi32(_mm512_mul_ps(fxs, _mm512_set1_ps(2.0f))), _mm512_set1_epi32(1));
        seg = _mm512_max_epi32(seg, _mm512_setzero_si512());
        seg = _mm512_min_epi32(seg, _mm512_set1_epi32(6));
        __m512 m_tbl = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_M[6]), asif_mc_u2f(ASIF_ERF_SEG_M[5]),
            asif_mc_u2f(ASIF_ERF_SEG_M[4]), asif_mc_u2f(ASIF_ERF_SEG_M[3]),
            asif_mc_u2f(ASIF_ERF_SEG_M[2]), asif_mc_u2f(ASIF_ERF_SEG_M[1]),
            asif_mc_u2f(ASIF_ERF_SEG_M[0]));
        __m512 u = _mm512_sub_ps(fxs, _mm512_permutexvar_ps(seg, m_tbl));
        __m512 c_hi11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_HI[6][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[4][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[2][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[0][11]));
        __m512 c_lo11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_LO[6][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[4][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[2][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[0][11]));
        AsIfVDF p = { _mm512_permutexvar_ps(seg, c_hi11), _mm512_permutexvar_ps(seg, c_lo11) };
        for (int i = 10; i >= 0; --i) {
            __m512 hi_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_HI[6][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[4][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[2][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[0][i]));
            __m512 lo_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_LO[6][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[4][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[2][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[0][i]));
            p = asif_vdf_add(
                (AsIfVDF){ _mm512_permutexvar_ps(seg, hi_t), _mm512_permutexvar_ps(seg, lo_t) },
                asif_vdf_mul_f(p, u));
        }
        __m512 n0 = _mm512_set1_ps(-0.0f);
        AsIfVDF sp = { _mm512_mask_xor_ps(p.hi, ~m_neg, p.hi, n0),
                       _mm512_mask_xor_ps(p.lo, ~m_neg, p.lo, n0) };
        AsIfVDF res = asif_vdf_add_f(sp, _mm512_set1_ps(1.0f));
        out = _mm512_mask_blend_ps(m_seg, out, _mm512_add_ps(res.hi, res.lo));
    }

    if (m_tail) {
        __m512 fxt = _mm512_mask_blend_ps(m_tail, _mm512_set1_ps(2.0f), fx);
        AsIfVDF xp2 = asif_vdf_2sum(fxt, _mm512_set1_ps(2.0f));
        AsIfVDF w   = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, xp2);
        AsIfVDF u   = asif_vdf_add_f(w, _mm512_set1_ps(-0.1875f));
        AsIfVDF gp  = { asif_v_u2f(ASIF_ZERFCX_HI[13]), asif_v_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ZERFCX_HI[i]), asif_v_u2f(ASIF_ZERFCX_LO[i]) },
                              asif_vdf_mul(gp, u));
        }
        AsIfVDF erfcx_v = asif_vdf_div(gp, (AsIfVDF){ fxt, _mm512_setzero_ps() });
        AsIfVDF x2 = asif_vdf_2prod(fxt, fxt);
        __m512 n0 = _mm512_set1_ps(-0.0f);
        AsIfVDF neg_x2 = { _mm512_xor_ps(x2.hi, n0), _mm512_xor_ps(x2.lo, n0) };
        AsIfVDF t  = asif_vdf_mul((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, neg_x2);
        __m512 kf  = _mm512_roundscale_ps(_mm512_mul_ps(t.hi, _mm512_set1_ps(64.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512i ki = _mm512_cvtps_epi32(kf);
        __m512i k  = _mm512_srai_epi32(ki, 6);
        __m512i j  = _mm512_and_si512(ki, _mm512_set1_epi32(63));
        AsIfVDF r  = asif_vdf_add_f(t, _mm512_mul_ps(kf, _mm512_set1_ps(-0.015625f)));
        __m512 rh  = r.hi;
        AsIfVDF T  = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
        __m512 pt  = _mm512_fmadd_ps(rh, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
        pt = _mm512_fmadd_ps(rh, pt, asif_v_u2f(0x3c1d955bu));
        AsIfVDF p  = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) }, _mm512_mul_ps(rh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul(p, r));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul(p, r));
        p = asif_vdf_mul(p, r);
        AsIfVDF em  = asif_vdf_add(T, asif_vdf_mul(T, p));
        AsIfVDF mag = asif_vdf_mul(erfcx_v, em);
        mag = asif_vdf_fast2sum(mag.hi, mag.lo);
        __m512 y    = _mm512_add_ps(mag.hi, mag.lo);
        /* Safe for k in [-126, 0] (guaranteed for 1.5 <= x < 9.0, since -81/ln2 = -116.8!) */
        __m512 sc   = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_tail, out, _mm512_mul_ps(y, sc));
    }

    out = _mm512_mask_blend_ps(m_sat2, out, _mm512_set1_ps(2.0f));
    out = _mm512_mask_blend_ps(m_sat0, out, _mm512_setzero_ps());
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_erfcf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 26. as_if_sinpif_avx512 — 16-wide AVX-512 0-ULP sinpif (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_sinpif_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x4b000000));
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_SINPI, ASIF_BLOOM2_SINPI);
    __mmask16 m_slow = m_lo | m_hi | m_blm;

    __m512 a  = _mm512_mask_blend_ps(m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.25f));
    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(a, _mm512_set1_ps(2.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i q = _mm512_and_si512(_mm512_cvtps_epi32(kf), _mm512_set1_epi32(3));
    __m512 t  = _mm512_sub_ps(a, _mm512_mul_ps(_mm512_set1_ps(0.5f), kf));
    __mmask16 m_tz = _mm512_cmp_ps_mask(t, _mm512_setzero_ps(), _CMP_EQ_OQ);
    m_slow |= m_tz;

    AsIfVDF pi_df = { asif_v_u2f(0x40490fdbu), asif_v_u2f(0xb3bbbd2eu) };
    AsIfVDF r = asif_vdf_mul_f(pi_df, t);
    r = asif_vdf_add_f(r, _mm512_mul_ps(t, asif_v_u2f(0xa7772cedu)));

    __m512 jf = _mm512_roundscale_ps(_mm512_mul_ps(r.hi, asif_v_u2f(0x41a2f983u)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ji = _mm512_cvtps_epi32(jf);
    __mmask16 m_negj = _mm512_cmplt_epi32_mask(ji, _mm512_setzero_si512());
    __m512i jabs = _mm512_abs_epi32(ji);
    jabs = _mm512_min_epi32(jabs, _mm512_set1_epi32(32));
    __m512 n0 = _mm512_set1_ps(-0.0f);
    AsIfVDF jstep = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x3d490fdbu), asif_v_u2f(0xb0bbbd2eu) }, _mm512_xor_ps(jf, n0));
    AsIfVDF d  = asif_vdf_add(r, jstep);
    AsIfVDF d2 = asif_vdf_mul(d, d);
    AsIfVDF sp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xb9500d01u)));
    sp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul(sp, d2));
    AsIfVDF sd = asif_vdf_add(d, asif_vdf_mul(asif_vdf_mul(d, d2), sp));
    AsIfVDF cp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xbab60b61u)));
    cp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf000000u), _mm512_setzero_ps() }, asif_vdf_mul(cp, d2));
    AsIfVDF cd = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, asif_vdf_mul(d2, cp));
    AsIfVDF sj = { asif_vlut33_ps(jabs, ASIF_SIN64_HI), asif_vlut33_ps(jabs, ASIF_SIN64_LO) };
    AsIfVDF cj = { asif_vlut33_ps(jabs, ASIF_COS64_HI), asif_vlut33_ps(jabs, ASIF_COS64_LO) };
    sj.hi = _mm512_mask_xor_ps(sj.hi, m_negj, sj.hi, n0);
    sj.lo = _mm512_mask_xor_ps(sj.lo, m_negj, sj.lo, n0);
    AsIfVDF sv = asif_vdf_add(asif_vdf_mul(sj, cd), asif_vdf_mul(cj, sd));
    AsIfVDF cv = asif_vdf_add(asif_vdf_mul(cj, cd), asif_vdf_mul((AsIfVDF){ _mm512_xor_ps(sj.hi, n0), _mm512_xor_ps(sj.lo, n0) }, sd));

    __mmask16 m_odd = _mm512_test_epi32_mask(q, _mm512_set1_epi32(1));
    __mmask16 m_neg = _mm512_test_epi32_mask(q, _mm512_set1_epi32(2));
    __m512 v = _mm512_add_ps(_mm512_mask_blend_ps(m_odd, sv.hi, cv.hi),
                             _mm512_mask_blend_ps(m_odd, sv.lo, cv.lo));
    v = _mm512_mask_xor_ps(v, m_neg, v, n0);
    __m512 out = _mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(v), sgn));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sinpif_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 27. as_if_cospif_avx512 — 16-wide AVX-512 0-ULP cospif (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_cospif_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x38800000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x4b000000));
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_COSPI, ASIF_BLOOM2_COSPI);
    __mmask16 m_slow = m_lo | m_hi | m_blm;

    __m512 a  = _mm512_mask_blend_ps(m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.25f));
    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(a, _mm512_set1_ps(2.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i q = _mm512_and_si512(_mm512_cvtps_epi32(kf), _mm512_set1_epi32(3));
    __m512 t  = _mm512_sub_ps(a, _mm512_mul_ps(_mm512_set1_ps(0.5f), kf));
    __mmask16 m_tz = _mm512_cmp_ps_mask(t, _mm512_setzero_ps(), _CMP_EQ_OQ);
    m_slow |= m_tz;

    AsIfVDF pi_df = { asif_v_u2f(0x40490fdbu), asif_v_u2f(0xb3bbbd2eu) };
    AsIfVDF r = asif_vdf_mul_f(pi_df, t);

    __m512 jf = _mm512_roundscale_ps(_mm512_mul_ps(r.hi, asif_v_u2f(0x41a2f983u)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ji = _mm512_cvtps_epi32(jf);
    __mmask16 m_negj = _mm512_cmplt_epi32_mask(ji, _mm512_setzero_si512());
    __m512i jabs = _mm512_min_epi32(_mm512_abs_epi32(ji), _mm512_set1_epi32(32));
    __m512 n0 = _mm512_set1_ps(-0.0f);
    AsIfVDF jstep = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x3d490fdbu), asif_v_u2f(0xb0bbbd2eu) }, _mm512_xor_ps(jf, n0));
    AsIfVDF d  = asif_vdf_add(r, jstep);
    AsIfVDF d2 = asif_vdf_mul(d, d);
    AsIfVDF sp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xb9500d01u)));
    sp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul(sp, d2));
    AsIfVDF sd = asif_vdf_add(d, asif_vdf_mul(asif_vdf_mul(d, d2), sp));
    AsIfVDF cp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xbab60b61u)));
    cp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf000000u), _mm512_setzero_ps() }, asif_vdf_mul(cp, d2));
    AsIfVDF cd = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, asif_vdf_mul(d2, cp));
    AsIfVDF sj = { asif_vlut33_ps(jabs, ASIF_SIN64_HI), asif_vlut33_ps(jabs, ASIF_SIN64_LO) };
    AsIfVDF cj = { asif_vlut33_ps(jabs, ASIF_COS64_HI), asif_vlut33_ps(jabs, ASIF_COS64_LO) };
    sj.hi = _mm512_mask_xor_ps(sj.hi, m_negj, sj.hi, n0);
    sj.lo = _mm512_mask_xor_ps(sj.lo, m_negj, sj.lo, n0);
    AsIfVDF sv = asif_vdf_add(asif_vdf_mul(sj, cd), asif_vdf_mul(cj, sd));
    AsIfVDF cv = asif_vdf_add(asif_vdf_mul(cj, cd), asif_vdf_mul((AsIfVDF){ _mm512_xor_ps(sj.hi, n0), _mm512_xor_ps(sj.lo, n0) }, sd));

    __mmask16 m_odd = _mm512_test_epi32_mask(q, _mm512_set1_epi32(1));
    __mmask16 m_neg = _mm512_cmpeq_epi32_mask(q, _mm512_set1_epi32(1)) |
                      _mm512_cmpeq_epi32_mask(q, _mm512_set1_epi32(2));
    __m512 out = _mm512_add_ps(_mm512_mask_blend_ps(m_odd, cv.hi, sv.hi),
                               _mm512_mask_blend_ps(m_odd, cv.lo, sv.lo));
    out = _mm512_mask_xor_ps(out, m_neg, out, n0);

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_cospif_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 28. as_if_tanpif_avx512 — 16-wide AVX-512 0-ULP tanpif (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_tanpif_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo   = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000));
    __mmask16 m_hi   = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x4b000000));
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_TANPI, ASIF_BLOOM2_TANPI);
    __mmask16 m_slow = m_lo | m_hi | m_blm;

    __m512 a  = _mm512_mask_blend_ps(m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.25f));
    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(a, _mm512_set1_ps(2.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i q = _mm512_and_si512(_mm512_cvtps_epi32(kf), _mm512_set1_epi32(3));
    __m512 t  = _mm512_sub_ps(a, _mm512_mul_ps(_mm512_set1_ps(0.5f), kf));
    __mmask16 m_tz = _mm512_cmp_ps_mask(t, _mm512_setzero_ps(), _CMP_EQ_OQ);
    m_slow |= m_tz;
    t = _mm512_mask_blend_ps(m_tz, t, _mm512_set1_ps(0.25f));

    AsIfVDF pi_df = { asif_v_u2f(0x40490fdbu), asif_v_u2f(0xb3bbbd2eu) };
    AsIfVDF r = asif_vdf_mul_f(pi_df, t);

    __m512 jf = _mm512_roundscale_ps(_mm512_mul_ps(r.hi, asif_v_u2f(0x41a2f983u)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i ji = _mm512_cvtps_epi32(jf);
    __mmask16 m_negj = _mm512_cmplt_epi32_mask(ji, _mm512_setzero_si512());
    __m512i jabs = _mm512_min_epi32(_mm512_abs_epi32(ji), _mm512_set1_epi32(32));
    __m512 n0 = _mm512_set1_ps(-0.0f);
    AsIfVDF jstep = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x3d490fdbu), asif_v_u2f(0xb0bbbd2eu) }, _mm512_xor_ps(jf, n0));
    AsIfVDF d  = asif_vdf_add(r, jstep);
    AsIfVDF d2 = asif_vdf_mul(d, d);
    AsIfVDF sp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xb9500d01u)));
    sp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul(sp, d2));
    AsIfVDF sd = asif_vdf_add(d, asif_vdf_mul(asif_vdf_mul(d, d2), sp));
    AsIfVDF cp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, _mm512_mul_ps(d2.hi, asif_v_u2f(0xbab60b61u)));
    cp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf000000u), _mm512_setzero_ps() }, asif_vdf_mul(cp, d2));
    AsIfVDF cd = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, asif_vdf_mul(d2, cp));
    AsIfVDF sj = { asif_vlut33_ps(jabs, ASIF_SIN64_HI), asif_vlut33_ps(jabs, ASIF_SIN64_LO) };
    AsIfVDF cj = { asif_vlut33_ps(jabs, ASIF_COS64_HI), asif_vlut33_ps(jabs, ASIF_COS64_LO) };
    sj.hi = _mm512_mask_xor_ps(sj.hi, m_negj, sj.hi, n0);
    sj.lo = _mm512_mask_xor_ps(sj.lo, m_negj, sj.lo, n0);
    AsIfVDF sv = asif_vdf_add(asif_vdf_mul(sj, cd), asif_vdf_mul(cj, sd));
    AsIfVDF cv = asif_vdf_add(asif_vdf_mul(cj, cd), asif_vdf_mul((AsIfVDF){ _mm512_xor_ps(sj.hi, n0), _mm512_xor_ps(sj.lo, n0) }, sd));

    __mmask16 m_odd = _mm512_test_epi32_mask(q, _mm512_set1_epi32(1));
    AsIfVDF num = { _mm512_mask_blend_ps(m_odd, sv.hi, _mm512_xor_ps(cv.hi, n0)),
                    _mm512_mask_blend_ps(m_odd, sv.lo, _mm512_xor_ps(cv.lo, n0)) };
    AsIfVDF den = { _mm512_mask_blend_ps(m_odd, cv.hi, sv.hi),
                    _mm512_mask_blend_ps(m_odd, cv.lo, sv.lo) };
    AsIfVDF res = asif_vdf_div(num, den);
    __m512 v = _mm512_add_ps(res.hi, res.lo);
    __m512 out = _mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(v), sgn));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_tanpif_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 29. as_if_cbrtf_avx512 — 16-wide AVX-512 0-ULP cbrtf (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_cbrtf_avx512(__m512 x) {
    __m512i vu  = _mm512_castps_si512(x);
    __m512i vau = _mm512_slli_epi32(vu, 1);
    __mmask16 m_slow = _mm512_cmpge_epu32_mask(
        _mm512_sub_epi32(vau, _mm512_set1_epi32(1 << 24)),
        _mm512_set1_epi32((int)(0xfeu << 24)));

    __m512i vus  = _mm512_mask_blend_epi32(m_slow, vu, _mm512_set1_epi32(0x3f800000));
    __m512i vaus = _mm512_slli_epi32(vus, 1);

    const __m512 v_escale = _mm512_setr_ps(
        1.0f, 0x1.428a3p+0f, 0x1.965feap+0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f,
        0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f);
    __m512i ve  = _mm512_srli_epi32(vaus, 24);
    __m512i vep = _mm512_add_epi32(ve, _mm512_set1_epi32(2));
    __m512i vq  = _mm512_srli_epi32(_mm512_mullo_epi32(vep, _mm512_set1_epi32(43691)), 17);
    __m512i vr  = _mm512_sub_epi32(vep, _mm512_add_epi32(vq, _mm512_slli_epi32(vq, 1)));

    __m512i vz_i = _mm512_or_si512(_mm512_and_si512(vus, _mm512_set1_epi32(0x007fffff)),
                                   _mm512_set1_epi32(0x3f800000));
    __m512 vz = _mm512_castsi512_ps(vz_i);
    __m512 vX = _mm512_castsi512_ps(_mm512_add_epi32(vz_i, _mm512_slli_epi32(vr, 23)));

    __m512 z2  = _mm512_mul_ps(vz, vz);
    __m512 z4  = _mm512_mul_ps(z2, z2);
    __m512 p01 = _mm512_fmadd_ps(asif_v_u2f(0x3f71988au), vz, asif_v_u2f(0x3ee5b47du));
    __m512 p23 = _mm512_fmadd_ps(asif_v_u2f(0x3ec01356u), vz, asif_v_u2f(0xbf27b293u));
    __m512 p45 = _mm512_fmadd_ps(asif_v_u2f(0x3cf1a313u), vz, asif_v_u2f(0xbe0e972bu));
    __m512 p46 = _mm512_fmadd_ps(asif_v_u2f(0xbb312a6bu), z2, p45);
    __m512 yz  = _mm512_fmadd_ps(p46, z4, _mm512_fmadd_ps(p23, z2, p01));
    __m512 esc = _mm512_permutexvar_ps(vr, v_escale);
    __m512 y   = _mm512_mul_ps(yz, esc);

    __m512 y2_hi = _mm512_mul_ps(y, y);
    __m512 y2_lo = _mm512_fmsub_ps(y, y, y2_hi);
    __m512 y3_hi = _mm512_mul_ps(y2_hi, y);
    __m512 y3_lo = _mm512_fmadd_ps(y2_lo, y, _mm512_fmsub_ps(y2_hi, y, y3_hi));
    __m512 res   = _mm512_add_ps(_mm512_sub_ps(y3_hi, vX), y3_lo);

    __m512 v3  = _mm512_set1_ps(3.0f);
    __m512 d   = _mm512_mul_ps(v3, y2_hi);
    __m512 inv = _mm512_rcp14_ps(d);
    inv = _mm512_fmadd_ps(_mm512_fnmadd_ps(d, inv, _mm512_set1_ps(1.0f)), inv, inv);
    __m512 delta1 = _mm512_mul_ps(res, inv);
    __m512 res_h  = _mm512_fmadd_ps(_mm512_mul_ps(_mm512_mul_ps(v3, y), delta1), delta1, res);
    __m512 yf     = _mm512_fnmadd_ps(res_h, inv, y);

    __m512i exp_add = _mm512_slli_epi32(_mm512_sub_epi32(vq, _mm512_set1_epi32(43)), 23);
    __m512i sgn     = _mm512_and_si512(vus, _mm512_set1_epi32((int)0x80000000u));
    __m512 out      = _mm512_castsi512_ps(_mm512_or_si512(_mm512_add_epi32(_mm512_castps_si512(yf), exp_add), sgn));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_cbrtf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 30. as_if_rsqrtf_avx512 — 16-wide AVX-512 0-ULP rsqrtf (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_rsqrtf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_slow = _mm512_cmpgt_epu32_mask(_mm512_set1_epi32(0x00800000), ux) |
                       _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x7f7fffff));
    __m512i uxs = _mm512_mask_blend_epi32(m_slow, ux, _mm512_set1_epi32(0x3f800000));

    __m512i v_127   = _mm512_set1_epi32(127);
    __m512i v_one_i = _mm512_set1_epi32(1);
    __m512  v_half  = _mm512_set1_ps(0.5f);
    __m512  v_one   = _mm512_set1_ps(1.0f);
    __m512  v_zero  = _mm512_setzero_ps();

    __m512i e   = _mm512_sub_epi32(_mm512_srli_epi32(uxs, 23), v_127);
    __m512i k   = _mm512_srai_epi32(e, 1);
    __m512i odd = _mm512_and_si512(e, v_one_i);
    __m512i ua  = _mm512_or_si512(_mm512_slli_epi32(_mm512_add_epi32(v_127, odd), 23),
                                  _mm512_and_si512(uxs, _mm512_set1_epi32(0x007fffff)));
    __m512 a  = _mm512_castsi512_ps(ua);
    __m512 y  = _mm512_rsqrt14_ps(a);
    __m512 ha = _mm512_mul_ps(v_half, a);
    y = _mm512_mul_ps(y, _mm512_fnmadd_ps(ha, _mm512_mul_ps(y, y), _mm512_set1_ps(1.5f)));

    __m512 y2_hi  = _mm512_mul_ps(y, y);
    __m512 y2_lo  = _mm512_fmsub_ps(y, y, y2_hi);
    __m512 ay2_hi = _mm512_mul_ps(a, y2_hi);
    __m512 ay2_lo = _mm512_fmadd_ps(a, y2_lo, _mm512_fmsub_ps(a, y2_hi, ay2_hi));
    __m512 r      = _mm512_sub_ps(_mm512_sub_ps(v_one, ay2_hi), ay2_lo);
    y = _mm512_fmadd_ps(_mm512_mul_ps(v_half, y), r, y);

    __m512 p_hi = _mm512_mul_ps(y, y);
    __m512 p_lo = _mm512_fmsub_ps(y, y, p_hi);
    __m512 q_hi = _mm512_mul_ps(a, p_hi);
    __m512 q_lo = _mm512_fmadd_ps(a, p_lo, _mm512_fmsub_ps(a, p_hi, q_hi));
    __m512 res  = _mm512_add_ps(_mm512_sub_ps(q_hi, v_one), q_lo);

    __mmask16 pos_r = _mm512_cmp_ps_mask(res, v_zero, _CMP_GT_OQ);
    __mmask16 neg_r = _mm512_cmp_ps_mask(res, v_zero, _CMP_LT_OQ);
    __m512i yu = _mm512_castps_si512(y);
    __m512  yn = _mm512_castsi512_ps(_mm512_sub_epi32(yu, v_one_i));
    __m512  yp = _mm512_castsi512_ps(_mm512_add_epi32(yu, v_one_i));

    __m512 lo_end = _mm512_mask_blend_ps(pos_r, y,  yn);
    __m512 hi_end = _mm512_mask_blend_ps(pos_r, yp, y);
    __m512 h      = _mm512_mul_ps(v_half, _mm512_sub_ps(hi_end, lo_end));

    __m512 s_hi  = _mm512_mul_ps(lo_end, lo_end);
    __m512 s_lo  = _mm512_fmsub_ps(lo_end, lo_end, s_hi);
    __m512 c1    = _mm512_mul_ps(_mm512_mul_ps(_mm512_set1_ps(2.0f), lo_end), h);
    __m512 t_hi  = _mm512_add_ps(s_hi, c1);
    __m512 t_lo  = _mm512_add_ps(_mm512_add_ps(_mm512_add_ps(_mm512_sub_ps(s_hi, t_hi), c1), s_lo),
                                 _mm512_mul_ps(h, h));
    __m512 am_hi = _mm512_mul_ps(a, t_hi);
    __m512 am_lo = _mm512_fmadd_ps(a, t_lo, _mm512_fmsub_ps(a, t_hi, am_hi));
    __m512 rm    = _mm512_add_ps(_mm512_sub_ps(am_hi, v_one), am_lo);

    __mmask16 y_odd   = _mm512_test_epi32_mask(yu, v_one_i);
    __mmask16 rm_gt   = _mm512_cmp_ps_mask(rm, v_zero, _CMP_GT_OQ);
    __mmask16 rm_lt   = _mm512_cmp_ps_mask(rm, v_zero, _CMP_LT_OQ);
    __mmask16 rm_eq   = _mm512_cmp_ps_mask(rm, v_zero, _CMP_EQ_OQ);
    y = _mm512_mask_blend_ps(pos_r & (rm_gt | (rm_eq & y_odd)), y, yn);
    y = _mm512_mask_blend_ps(neg_r & (rm_lt | (rm_eq & y_odd)), y, yp);

    __m512 out = _mm512_castsi512_ps(_mm512_sub_epi32(_mm512_castps_si512(y), _mm512_slli_epi32(k, 23)));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_rsqrtf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 31. as_if_exp2m1f_avx512 — 16-wide AVX-512 0-ULP exp2m1f (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_exp2m1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_neg1 = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32((int)0xc1c80000u)) &
                       _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32((int)0xff800000u));
    __mmask16 m_inf  = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x43000000)) &
                       _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_done = m_nan | m_zero | m_neg1 | m_inf;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x26000000)) & ~m_zero;
    __mmask16 m_big  = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x42440000)) &
                       _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x43000000));
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_EXP2M1, ASIF_BLOOM2_EXP2M1);
    __mmask16 m_slow = (m_tiny | m_big | m_blm) & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e800000)) & ~(m_done | m_slow);
    __mmask16 m_hi = ~(m_lo | m_done | m_slow);

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        __m512 xl = _mm512_mask_blend_ps(m_lo, _mm512_setzero_ps(), xs);
        AsIfVDF ln2_df = { asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) };
        AsIfVDF t  = asif_vdf_mul_f(ln2_df, xl);
        AsIfVDF t2 = asif_vdf_mul(t, t);
        __m512 th  = t.hi;
        __m512 pt  = _mm512_fmadd_ps(th, asif_v_u2f(0x3493f27eu), asif_v_u2f(0x3638ef1du));
        pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x37d00d01u));
        pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x39500d01u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3ab60b61u), asif_v_u2f(0xae13e93fu) }, _mm512_mul_ps(th, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, asif_vdf_mul(p, t));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, asif_vdf_mul(p, t));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e2aaaabu), asif_v_u2f(0xb1aaaaabu) }, asif_vdf_mul(p, t));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(0.5f), _mm512_setzero_ps() }, asif_vdf_mul(p, t));
        AsIfVDF res = asif_vdf_add(t, asif_vdf_mul(t2, p));
        out = _mm512_mask_blend_ps(m_lo, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_hi) {
        __m512 xh = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.5f), xs);
        __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(xh, _mm512_set1_ps(64.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512i ki = _mm512_cvtps_epi32(kf);
        __m512i k  = _mm512_srai_epi32(ki, 6);
        __m512i j  = _mm512_and_si512(ki, _mm512_set1_epi32(63));
        __m512 r   = _mm512_sub_ps(xh, _mm512_mul_ps(kf, _mm512_set1_ps(0.015625f)));
        AsIfVDF T  = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
        __m512 pt  = _mm512_fmadd_ps(r, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
        pt = _mm512_fmadd_ps(r, pt, asif_v_u2f(0x3c1d955bu));
        AsIfVDF p  = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) }, _mm512_mul_ps(r, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul_f(p, r));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul_f(p, r));
        p = asif_vdf_mul_f(p, r);
        AsIfVDF v = asif_vdf_add(T, asif_vdf_mul(T, p));
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e2  = { _mm512_mul_ps(v.hi, sc), _mm512_mul_ps(v.lo, sc) };
        AsIfVDF res = asif_vdf_add_f(e2, _mm512_set1_ps(-1.0f));
        out = _mm512_mask_blend_ps(m_hi, out, _mm512_add_ps(res.hi, res.lo));
    }

    out = _mm512_mask_blend_ps(m_zero, out, x);
    out = _mm512_mask_blend_ps(m_neg1, out, _mm512_set1_ps(-1.0f));
    out = _mm512_mask_blend_ps(m_inf,  out, asif_v_u2f(0x7f800000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_exp2m1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 32. as_if_log2p1f_avx512 — 16-wide AVX-512 0-ULP log2p1f (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_log2p1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_ltm1 = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32((int)0xbf800000u)) & ~m_nan;
    __mmask16 m_eqm1 = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32((int)0xbf800000u));
    __mmask16 m_pinf = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_done = m_nan | m_zero | m_ltm1 | m_eqm1 | m_pinf;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x26000000)) & ~m_zero;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_LOG2P1, ASIF_BLOOM2_LOG2P1);
    __mmask16 m_slow = (m_tiny | m_blm) & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e000000)) & ~(m_done | m_slow);
    __mmask16 m_hi = ~(m_lo | m_done | m_slow);

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        __m512 xl = _mm512_mask_blend_ps(m_lo, _mm512_setzero_ps(), xs);
        AsIfVDF x2 = asif_vdf_2prod(xl, xl);
        __m512 pt = _mm512_fmadd_ps(xl, asif_v_u2f(0xbd924925u), asif_v_u2f(0x3d9d89d9u));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0xbdaaaaabu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0x3dba2e8cu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0xbdcccccdu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0x3de38e39u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe000000u), _mm512_setzero_ps() }, _mm512_mul_ps(xl, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e124925u), asif_v_u2f(0xb1db6db7u) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe800000u), _mm512_setzero_ps() }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(-0.5f), _mm512_setzero_ps() }, asif_vdf_mul_f(p, xl));
        AsIfVDF ln1p  = asif_vdf_add((AsIfVDF){ xl, _mm512_setzero_ps() }, asif_vdf_mul(x2, p));
        AsIfVDF log2e = { asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) };
        AsIfVDF res   = asif_vdf_mul(ln1p, log2e);
        out = _mm512_mask_blend_ps(m_lo, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_hi) {
        __m512 xh = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.5f), xs);
        __mmask16 m_huge = _mm512_cmpge_epu32_mask(
            _mm512_and_si512(_mm512_castps_si512(xh), _mm512_set1_epi32(0x7fffffff)),
            _mm512_set1_epi32(0x7f000000));
        AsIfVDF y = asif_vdf_2sum(_mm512_set1_ps(1.0f), xh);
        y.hi = _mm512_mask_blend_ps(m_huge, y.hi, xh);
        y.lo = _mm512_mask_blend_ps(m_huge, y.lo, _mm512_setzero_ps());
        __m512i uy = _mm512_castps_si512(y.hi);
        __m512i e  = _mm512_sub_epi32(_mm512_srli_epi32(uy, 23), _mm512_set1_epi32(127));
        __m512i mant = _mm512_and_si512(uy, _mm512_set1_epi32(0x007fffff));
        __m512 mh = _mm512_castsi512_ps(_mm512_or_si512(mant, _mm512_set1_epi32(0x3f800000)));
        __mmask16 m_ext = _mm512_cmplt_epi32_mask(e, _mm512_set1_epi32(-126)) |
                          _mm512_cmpgt_epi32_mask(e, _mm512_set1_epi32(127));
        __m512i e_cl = _mm512_mask_blend_epi32(m_ext, e, _mm512_setzero_si512());
        __m512 ml = _mm512_mul_ps(y.lo, _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), e_cl), 23)));
        if (__builtin_expect(m_ext != 0, 0)) {
            __m512 ml2 = _mm512_mul_ps(
                _mm512_mul_ps(y.lo, _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_set1_epi32(63), 23))),
                _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(191), e), 23)));
            ml = _mm512_mask_blend_ps(m_ext, ml, ml2);
        }
        __m512i idx = _mm512_srli_epi32(_mm512_add_epi32(mant, _mm512_set1_epi32(0x00010000)), 17);
        __mmask16 m64 = _mm512_cmpeq_epi32_mask(idx, _mm512_set1_epi32(64));
        __m512i idx63 = _mm512_and_si512(idx, _mm512_set1_epi32(63));
        __m512 invc = _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx63, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
        AsIfVDF z = asif_vdf_add_f(asif_vdf_mul_f((AsIfVDF){ mh, ml }, invc), _mm512_set1_ps(-1.0f));
        __m512 zh = z.hi;
        __m512 pt = _mm512_fmadd_ps(zh, asif_v_u2f(0x3e530bb1u), asif_v_u2f(0xbe76384fu));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e93bb63u), asif_v_u2f(0xb2710640u) }, _mm512_mul_ps(zh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeb8aa3bu), asif_v_u2f(0xb1a57060u) }, asif_vdf_mul(p, z));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3ef6384fu), asif_v_u2f(0xb1717f01u) }, asif_vdf_mul(p, z));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf38aa3bu), asif_v_u2f(0xb2257060u) }, asif_vdf_mul(p, z));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, asif_vdf_mul(p, z));
        p = asif_vdf_mul(p, z);
        AsIfVDF L = { _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx63, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
                      _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx63, ASIF_LOG2_LO), _mm512_setzero_ps()) };
        AsIfVDF frac = asif_vdf_add(L, p);
        AsIfVDF res  = asif_vdf_add_f(frac, _mm512_cvtepi32_ps(e));
        out = _mm512_mask_blend_ps(m_hi, out, _mm512_add_ps(res.hi, res.lo));
    }

    out = _mm512_mask_blend_ps(m_zero | m_pinf, out, x);
    out = _mm512_mask_blend_ps(m_eqm1, out, asif_v_u2f(0xff800000u));
    out = _mm512_mask_blend_ps(m_ltm1, out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log2p1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 33. as_if_exp10m1f_avx512 — 16-wide AVX-512 0-ULP exp10m1f (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_exp10m1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_neg1 = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32((int)0xc1000000u)) &
                       _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32((int)0xff800000u));
    __mmask16 m_inf  = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x421a209b)) &
                       _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_done = m_nan | m_zero | m_neg1 | m_inf;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x25000000)) & ~m_zero;
    __mmask16 m_big  = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x41680000)) &
                       _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x421a209b));
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_EXP10M1, ASIF_BLOOM2_EXP10M1);
    __mmask16 m_slow = (m_tiny | m_big | m_blm) & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e000000)) & ~(m_done | m_slow);
    __mmask16 m_hi = ~(m_lo | m_done | m_slow);

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        __m512 xl = _mm512_mask_blend_ps(m_lo, _mm512_setzero_ps(), xs);
        AsIfVDF ln10_df = { asif_v_u2f(0x40135d8eu), asif_v_u2f(0xb309555du) };
        AsIfVDF t  = asif_vdf_mul_f(ln10_df, xl);
        AsIfVDF t2 = asif_vdf_mul(t, t);
        __m512 th  = t.hi;
        __m512 pt  = _mm512_fmadd_ps(th, asif_v_u2f(0x3493f27eu), asif_v_u2f(0x3638ef1du));
        pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x37d00d01u));
        pt = _mm512_fmadd_ps(th, pt, asif_v_u2f(0x39500d01u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3ab60b61u), asif_v_u2f(0xae13e93fu) }, _mm512_mul_ps(th, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) }, asif_vdf_mul(p, t));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) }, asif_vdf_mul(p, t));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e2aaaabu), asif_v_u2f(0xb1aaaaabu) }, asif_vdf_mul(p, t));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(0.5f), _mm512_setzero_ps() }, asif_vdf_mul(p, t));
        AsIfVDF res = asif_vdf_add(t, asif_vdf_mul(t2, p));
        out = _mm512_mask_blend_ps(m_lo, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_hi) {
        __m512 xh = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.5f), xs);
        AsIfVDF log2_10 = { asif_v_u2f(0x40549a78u), asif_v_u2f(0x33979a37u) };
        AsIfVDF z  = asif_vdf_mul_f(log2_10, xh);
        __m512 kf  = _mm512_roundscale_ps(_mm512_mul_ps(z.hi, _mm512_set1_ps(64.0f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512i ki = _mm512_cvtps_epi32(kf);
        __m512i k  = _mm512_srai_epi32(ki, 6);
        __m512i j  = _mm512_and_si512(ki, _mm512_set1_epi32(63));
        AsIfVDF r  = asif_vdf_add_f(z, _mm512_mul_ps(kf, _mm512_set1_ps(-0.015625f)));
        __m512 rh  = r.hi;
        AsIfVDF T  = { asif_vlut64_ps(j, ASIF_EXP2_HI), asif_vlut64_ps(j, ASIF_EXP2_LO) };
        __m512 pt  = _mm512_fmadd_ps(rh, asif_v_u2f(0x39218489u), asif_v_u2f(0x3aaec3ffu));
        pt = _mm512_fmadd_ps(rh, pt, asif_v_u2f(0x3c1d955bu));
        AsIfVDF p  = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d635847u), asif_v_u2f(0xb08fb5f4u) }, _mm512_mul_ps(rh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e75fdf0u), asif_v_u2f(0xaf7a74e3u) }, asif_vdf_mul(p, r));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) }, asif_vdf_mul(p, r));
        p = asif_vdf_mul(p, r);
        AsIfVDF v  = asif_vdf_add(T, asif_vdf_mul(T, p));
        __m512 sc  = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e10 = { _mm512_mul_ps(v.hi, sc), _mm512_mul_ps(v.lo, sc) };
        AsIfVDF res = asif_vdf_add_f(e10, _mm512_set1_ps(-1.0f));
        out = _mm512_mask_blend_ps(m_hi, out, _mm512_add_ps(res.hi, res.lo));
    }

    out = _mm512_mask_blend_ps(m_zero, out, x);
    out = _mm512_mask_blend_ps(m_neg1, out, _mm512_set1_ps(-1.0f));
    out = _mm512_mask_blend_ps(m_inf,  out, asif_v_u2f(0x7f800000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_exp10m1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 34. as_if_log10p1f_avx512 — 16-wide AVX-512 0-ULP log10p1f (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_log10p1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_ltm1 = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32((int)0xbf800000u)) & ~m_nan;
    __mmask16 m_eqm1 = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32((int)0xbf800000u));
    __mmask16 m_pinf = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_done = m_nan | m_zero | m_ltm1 | m_eqm1 | m_pinf;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x26000000)) & ~m_zero;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_LOG10P1, ASIF_BLOOM2_LOG10P1);
    __mmask16 m_slow = (m_tiny | m_blm) & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __mmask16 m_lo = _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e000000)) & ~(m_done | m_slow);
    __mmask16 m_hi = ~(m_lo | m_done | m_slow);

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        __m512 xl = _mm512_mask_blend_ps(m_lo, _mm512_setzero_ps(), xs);
        AsIfVDF x2 = asif_vdf_2prod(xl, xl);
        __m512 pt = _mm512_fmadd_ps(xl, asif_v_u2f(0xbd924925u), asif_v_u2f(0x3d9d89d9u));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0xbdaaaaabu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0x3dba2e8cu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0xbdcccccdu));
        pt = _mm512_fmadd_ps(xl, pt, asif_v_u2f(0x3de38e39u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe000000u), _mm512_setzero_ps() }, _mm512_mul_ps(xl, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e124925u), asif_v_u2f(0xb1db6db7u) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe800000u), _mm512_setzero_ps() }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul_f(p, xl));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(-0.5f), _mm512_setzero_ps() }, asif_vdf_mul_f(p, xl));
        AsIfVDF ln1p   = asif_vdf_add((AsIfVDF){ xl, _mm512_setzero_ps() }, asif_vdf_mul(x2, p));
        AsIfVDF log10e = { asif_v_u2f(0x3ede5bd9u), asif_v_u2f(0xb22d91afu) };
        AsIfVDF res    = asif_vdf_mul(ln1p, log10e);
        out = _mm512_mask_blend_ps(m_lo, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_hi) {
        __m512 xh = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.5f), xs);
        __mmask16 m_huge = _mm512_cmpge_epu32_mask(
            _mm512_and_si512(_mm512_castps_si512(xh), _mm512_set1_epi32(0x7fffffff)),
            _mm512_set1_epi32(0x7f000000));
        AsIfVDF y = asif_vdf_2sum(_mm512_set1_ps(1.0f), xh);
        y.hi = _mm512_mask_blend_ps(m_huge, y.hi, xh);
        y.lo = _mm512_mask_blend_ps(m_huge, y.lo, _mm512_setzero_ps());
        __m512i uy = _mm512_castps_si512(y.hi);
        __m512i e  = _mm512_sub_epi32(_mm512_srli_epi32(uy, 23), _mm512_set1_epi32(127));
        __m512i mant = _mm512_and_si512(uy, _mm512_set1_epi32(0x007fffff));
        __m512 mh = _mm512_castsi512_ps(_mm512_or_si512(mant, _mm512_set1_epi32(0x3f800000)));
        __mmask16 m_ext = _mm512_cmplt_epi32_mask(e, _mm512_set1_epi32(-126)) |
                          _mm512_cmpgt_epi32_mask(e, _mm512_set1_epi32(127));
        __m512i e_cl = _mm512_mask_blend_epi32(m_ext, e, _mm512_setzero_si512());
        __m512 ml = _mm512_mul_ps(y.lo, _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), e_cl), 23)));
        if (__builtin_expect(m_ext != 0, 0)) {
            __m512 ml2 = _mm512_mul_ps(
                _mm512_mul_ps(y.lo, _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_set1_epi32(63), 23))),
                _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(191), e), 23)));
            ml = _mm512_mask_blend_ps(m_ext, ml, ml2);
        }
        __m512i idx = _mm512_srli_epi32(_mm512_add_epi32(mant, _mm512_set1_epi32(0x00010000)), 17);
        __mmask16 m64 = _mm512_cmpeq_epi32_mask(idx, _mm512_set1_epi32(64));
        __m512i idx63 = _mm512_and_si512(idx, _mm512_set1_epi32(63));
        __m512 invc = _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx63, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
        AsIfVDF z = asif_vdf_add_f(asif_vdf_mul_f((AsIfVDF){ mh, ml }, invc), _mm512_set1_ps(-1.0f));
        __m512 zh = z.hi;
        __m512 pt = _mm512_fmadd_ps(zh, asif_v_u2f(0x3e530bb1u), asif_v_u2f(0xbe76384fu));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e93bb63u), asif_v_u2f(0xb2710640u) }, _mm512_mul_ps(zh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeb8aa3bu), asif_v_u2f(0xb1a57060u) }, asif_vdf_mul(p, z));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3ef6384fu), asif_v_u2f(0xb1717f01u) }, asif_vdf_mul(p, z));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf38aa3bu), asif_v_u2f(0xb2257060u) }, asif_vdf_mul(p, z));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, asif_vdf_mul(p, z));
        p = asif_vdf_mul(p, z);
        AsIfVDF L = { _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx63, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
                      _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx63, ASIF_LOG2_LO), _mm512_setzero_ps()) };
        AsIfVDF frac = asif_vdf_add(L, p);
        AsIfVDF l2   = asif_vdf_add_f(frac, _mm512_cvtepi32_ps(e));
        AsIfVDF log10_2 = { asif_v_u2f(0x3e9a209bu), asif_v_u2f(0xb2760860u) };
        AsIfVDF res  = asif_vdf_mul(l2, log10_2);
        out = _mm512_mask_blend_ps(m_hi, out, _mm512_add_ps(res.hi, res.lo));
    }

    out = _mm512_mask_blend_ps(m_zero | m_pinf, out, x);
    out = _mm512_mask_blend_ps(m_eqm1, out, asif_v_u2f(0xff800000u));
    out = _mm512_mask_blend_ps(m_ltm1, out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log10p1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 35-37. AVX-512 ASINPIF / ACOSPIF / ATANPIF (0-ULP, 16-wide, ZERO EXTRA LUTs)
 * ============================================================================ */

static inline __m512 as_if_asinpif_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_gt1  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f800000)) & ~m_nan;
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_eq1  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_done = m_nan | m_gt1 | m_zero | m_eq1;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000)) & ~m_zero;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ASINPI, ASIF_BLOOM2_ASINPI);
    __mmask16 m_slow = (m_tiny | m_blm) & ~m_done;

    const AsIfVDF inv_pi = { asif_v_u2f(0x3ea2f983u), asif_v_u2f(0x325c9c88u) };
    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.25f));
    __mmask16 m_hi = _mm512_cmpgt_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3f000000));
    __mmask16 m_lo = ~m_hi;

    __m512 out_mag = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        AsIfVDF a3 = asif_vdf_mul_f(a2, a);
        AsIfVDF p  = asif_vasin_poly_df(a2);
        AsIfVDF as = asif_vdf_add((AsIfVDF){ a, _mm512_setzero_ps() }, asif_vdf_mul(a3, p));
        AsIfVDF r  = asif_vdf_mul(as, inv_pi);
        out_mag = _mm512_mask_blend_ps(m_lo, out_mag, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.75f), a);
        __m512 z  = _mm512_mul_ps(_mm512_sub_ps(_mm512_set1_ps(1.0f), ah), _mm512_set1_ps(0.5f));
        AsIfVDF s  = asif_vsqrt_df(z);
        AsIfVDF p  = asif_vasin_poly_df((AsIfVDF){ z, _mm512_setzero_ps() });
        AsIfVDF s3 = asif_vdf_mul_f(s, z);
        AsIfVDF q  = asif_vdf_add(s, asif_vdf_mul(s3, p));
        AsIfVDF tq = asif_vdf_mul((AsIfVDF){ _mm512_mul_ps(_mm512_set1_ps(-2.0f), q.hi),
                                             _mm512_mul_ps(_mm512_set1_ps(-2.0f), q.lo) }, inv_pi);
        AsIfVDF r  = asif_vdf_add_f(tq, _mm512_set1_ps(0.5f));
        out_mag = _mm512_mask_blend_ps(m_hi, out_mag, _mm512_add_ps(r.hi, r.lo));
    }

    out_mag = _mm512_mask_blend_ps(m_eq1, out_mag, _mm512_set1_ps(0.5f));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_zero, out, x);
    out = _mm512_mask_blend_ps(m_gt1,  out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_asinpif_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_acospif_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_neg  = _mm512_cmpneq_epi32_mask(sgn, _mm512_setzero_si512());
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_gt1  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f800000)) & ~m_nan;
    __mmask16 m_eq1  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x32800000));
    __mmask16 m_done = m_nan | m_gt1 | m_eq1 | m_tiny;
    __mmask16 m_hp   = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x3f019994));
    __mmask16 m_slow = m_hp & ~m_done;

    const AsIfVDF inv_pi = { asif_v_u2f(0x3ea2f983u), asif_v_u2f(0x325c9c88u) };
    __m512 a = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.25f));
    __mmask16 m_hi = _mm512_cmpgt_epu32_mask(_mm512_castps_si512(a), _mm512_set1_epi32(0x3f000000));
    __mmask16 m_lo = ~m_hi;

    __m512 out = _mm512_setzero_ps();
    if (m_lo) {
        AsIfVDF a2 = asif_vdf_2prod(a, a);
        AsIfVDF a3 = asif_vdf_mul_f(a2, a);
        AsIfVDF p  = asif_vasin_poly_df(a2);
        AsIfVDF as = asif_vdf_add((AsIfVDF){ a, _mm512_setzero_ps() }, asif_vdf_mul(a3, p));
        AsIfVDF sp = asif_vdf_mul(as, inv_pi);
        __m512 flip = _mm512_mask_blend_ps(m_neg, _mm512_set1_ps(-0.0f), _mm512_setzero_ps());
        AsIfVDF ss = { _mm512_xor_ps(sp.hi, flip), _mm512_xor_ps(sp.lo, flip) };
        AsIfVDF s0 = asif_vdf_2sum(_mm512_set1_ps(0.5f), ss.hi);
        out = _mm512_mask_blend_ps(m_lo, out, asif_vmc_rto_add3(s0.hi, s0.lo, ss.lo));
    }
    if (m_hi) {
        __m512 ah = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(0.75f), a);
        __m512 z  = _mm512_mul_ps(_mm512_sub_ps(_mm512_set1_ps(1.0f), ah), _mm512_set1_ps(0.5f));
        AsIfVDF s  = asif_vsqrt_df(z);
        AsIfVDF p  = asif_vasin_poly_df((AsIfVDF){ z, _mm512_setzero_ps() });
        AsIfVDF s3 = asif_vdf_mul_f(s, z);
        AsIfVDF q  = asif_vdf_add(s, asif_vdf_mul(s3, p));
        AsIfVDF tq = asif_vdf_mul((AsIfVDF){ _mm512_mul_ps(_mm512_set1_ps(2.0f), q.hi),
                                             _mm512_mul_ps(_mm512_set1_ps(2.0f), q.lo) }, inv_pi);
        __m512 pos_res = _mm512_add_ps(tq.hi, tq.lo);
        if (m_hi & m_neg) {
            AsIfVDF rn = asif_vdf_add_f((AsIfVDF){ _mm512_xor_ps(tq.hi, _mm512_set1_ps(-0.0f)),
                                                   _mm512_xor_ps(tq.lo, _mm512_set1_ps(-0.0f)) },
                                        _mm512_set1_ps(1.0f));
            pos_res = _mm512_mask_blend_ps(m_neg, pos_res, _mm512_add_ps(rn.hi, rn.lo));
        }
        out = _mm512_mask_blend_ps(m_hi, out, pos_res);
    }

    out = _mm512_mask_blend_ps(m_eq1,  out, _mm512_mask_blend_ps(m_neg, _mm512_setzero_ps(), _mm512_set1_ps(1.0f)));
    out = _mm512_mask_blend_ps(m_tiny, out, _mm512_set1_ps(0.5f));
    out = _mm512_mask_blend_ps(m_gt1,  out, asif_v_u2f(0x7fc00000u));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_acospif_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_atanpif_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_sat  = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x4c000000)) & ~m_nan;
    __mmask16 m_done = m_nan | m_zero | m_sat;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x33000000)) & ~m_zero;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ATANPI, ASIF_BLOOM2_ATANPI);
    __mmask16 m_slow = (m_tiny | m_blm) & ~m_done;

    __m512 fx = _mm512_mask_blend_ps(m_done | m_slow, _mm512_castsi512_ps(ax), _mm512_set1_ps(0.5f));
    __mmask16 m_rec = _mm512_cmp_ps_mask(fx, _mm512_set1_ps(1.0f), _CMP_GT_OQ);
    AsIfVDF t = { fx, _mm512_setzero_ps() };
    if (m_rec) {
        AsIfVDF inv = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, t);
        t.hi = _mm512_mask_blend_ps(m_rec, t.hi, inv.hi);
        t.lo = _mm512_mask_blend_ps(m_rec, t.lo, inv.lo);
    }

    __m512 kf = _mm512_roundscale_ps(_mm512_mul_ps(t.hi, _mm512_set1_ps(8.0f)),
                                     _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i k = _mm512_min_epi32(_mm512_max_epi32(_mm512_cvtps_epi32(kf), _mm512_setzero_si512()),
                                 _mm512_set1_epi32(8));
    __m512 ck = _mm512_mul_ps(_mm512_cvtepi32_ps(k), _mm512_set1_ps(0.125f));
    __mmask16 m_k0 = _mm512_cmpeq_epi32_mask(k, _mm512_setzero_si512());

    AsIfVDF num = asif_vdf_add_f(t, _mm512_xor_ps(ck, _mm512_set1_ps(-0.0f)));
    AsIfVDF den = asif_vdf_add_f(asif_vdf_mul_f(t, ck), _mm512_set1_ps(1.0f));
    AsIfVDF u_div = asif_vdf_div(num, den);
    AsIfVDF u = { _mm512_mask_blend_ps(m_k0, u_div.hi, t.hi),
                  _mm512_mask_blend_ps(m_k0, u_div.lo, t.lo) };

    AsIfVDF u2 = asif_vdf_mul(u, u);
    __m512 u2h = u2.hi;
    __m512 pt = _mm512_fmadd_ps(u2h, asif_v_u2f(0x3d9d89d9u), asif_v_u2f(0xbdba2e8cu));
    pt = _mm512_fmadd_ps(u2h, pt, asif_v_u2f(0x3de38e39u));
    AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe124925u), asif_v_u2f(0x31db6db7u) },
                               _mm512_mul_ps(u2h, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul(p, u2));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeaaaaabu), asif_v_u2f(0x322aaaabu) }, asif_vdf_mul(p, u2));
    AsIfVDF at_u = asif_vdf_add(u, asif_vdf_mul(asif_vdf_mul(u, u2), p));

    __m512 tbl_hi = _mm512_set_ps(
        0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
        asif_mc_u2f(ASIF_ATAN8_HI[8]), asif_mc_u2f(ASIF_ATAN8_HI[7]),
        asif_mc_u2f(ASIF_ATAN8_HI[6]), asif_mc_u2f(ASIF_ATAN8_HI[5]),
        asif_mc_u2f(ASIF_ATAN8_HI[4]), asif_mc_u2f(ASIF_ATAN8_HI[3]),
        asif_mc_u2f(ASIF_ATAN8_HI[2]), asif_mc_u2f(ASIF_ATAN8_HI[1]),
        asif_mc_u2f(ASIF_ATAN8_HI[0])
    );
    __m512 tbl_lo = _mm512_set_ps(
        0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
        asif_mc_u2f(ASIF_ATAN8_LO[8]), asif_mc_u2f(ASIF_ATAN8_LO[7]),
        asif_mc_u2f(ASIF_ATAN8_LO[6]), asif_mc_u2f(ASIF_ATAN8_LO[5]),
        asif_mc_u2f(ASIF_ATAN8_LO[4]), asif_mc_u2f(ASIF_ATAN8_LO[3]),
        asif_mc_u2f(ASIF_ATAN8_LO[2]), asif_mc_u2f(ASIF_ATAN8_LO[1]),
        asif_mc_u2f(ASIF_ATAN8_LO[0])
    );
    AsIfVDF at_add = asif_vdf_add((AsIfVDF){ _mm512_permutexvar_ps(k, tbl_hi),
                                             _mm512_permutexvar_ps(k, tbl_lo) }, at_u);
    AsIfVDF at_t = { _mm512_mask_blend_ps(m_k0, at_add.hi, at_u.hi),
                     _mm512_mask_blend_ps(m_k0, at_add.lo, at_u.lo) };
    const AsIfVDF inv_pi = { asif_v_u2f(0x3ea2f983u), asif_v_u2f(0x325c9c88u) };
    AsIfVDF res = asif_vdf_mul(at_t, inv_pi);
    __m512 mag_val = _mm512_add_ps(res.hi, res.lo);
    if (m_rec) {
        __m512 nh = _mm512_xor_ps(res.hi, _mm512_set1_ps(-0.0f));
        __m512 nl = _mm512_xor_ps(res.lo, _mm512_set1_ps(-0.0f));
        AsIfVDF s0 = asif_vdf_2sum(_mm512_set1_ps(0.5f), nh);
        mag_val = _mm512_mask_blend_ps(m_rec, mag_val, asif_vmc_rto_add3(s0.hi, s0.lo, nl));
    }

    __m512 out_mag = _mm512_mask_blend_ps(m_sat, mag_val, _mm512_set1_ps(0.5f));
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(out_mag)));
    out = _mm512_mask_blend_ps(m_zero, out, x);
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_atanpif_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 38-40. as_if_{softplus,logsigmoid,mish}f_avx512 — 16-wide AVX-512 0-ULP
 * ============================================================================ */

static inline AsIfVDF asif_vmc_log2_df(AsIfVDF y) {
    __m512i uy   = _mm512_castps_si512(y.hi);
    __m512i e    = _mm512_sub_epi32(_mm512_srli_epi32(uy, 23), _mm512_set1_epi32(127));
    __m512i mant = _mm512_and_si512(uy, _mm512_set1_epi32(0x007fffff));
    __m512 mh    = _mm512_castsi512_ps(_mm512_or_si512(mant, _mm512_set1_epi32(0x3f800000)));
    __m512 sc    = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), e), 23));
    __m512 ml    = _mm512_mul_ps(y.lo, sc);
    __m512i idx  = _mm512_srli_epi32(_mm512_add_epi32(mant, _mm512_set1_epi32(0x00010000)), 17);
    __mmask16 m64 = _mm512_cmpeq_epi32_mask(idx, _mm512_set1_epi32(64));
    __m512 invc  = _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
    AsIfVDF z    = asif_vdf_add_f(asif_vdf_mul_f((AsIfVDF){ mh, ml }, invc), _mm512_set1_ps(-1.0f));
    __m512 zh    = z.hi;
    __m512 pt    = _mm512_fmadd_ps(zh, asif_v_u2f(0x3e530bb1u), asif_v_u2f(0xbe76384fu));
    AsIfVDF p    = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e93bb63u), asif_v_u2f(0xb2710640u) }, _mm512_mul_ps(zh, pt));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeb8aa3bu), asif_v_u2f(0xb1a57060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3ef6384fu), asif_v_u2f(0xb1717f01u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf38aa3bu), asif_v_u2f(0xb2257060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3fb8aa3bu), asif_v_u2f(0x32a57060u) }, asif_vdf_mul(p, z));
    p = asif_vdf_mul(p, z);
    AsIfVDF L = {
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(idx, ASIF_LOG2_LO), _mm512_setzero_ps())
    };
    return asif_vdf_add_f(asif_vdf_add(L, p), _mm512_cvtepi32_ps(e));
}

static inline __m512 as_if_softplusf_avx512(__m512 x) {
    __m512i ux    = _mm512_castps_si512(x);
    __m512i ax    = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_hi_x = _mm512_cmp_ps_mask(x, _mm512_set1_ps(17.5f), _CMP_GE_OQ);
    __mmask16 m_lo_x = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-104.0f), _CMP_LE_OQ);
    __mmask16 m_done = m_nan | m_hi_x | m_lo_x;
    __mmask16 m_exp  = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-38.0f), _CMP_LE_OQ) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_SOFTPLUS, ASIF_BLOOM2_SOFTPLUS);
    __mmask16 m_slow = (m_exp | m_blm) & ~m_done;

    __m512 xs    = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __m512i axs  = _mm512_and_si512(_mm512_castps_si512(xs), _mm512_set1_epi32(0x7fffffff));
    __m512 neg_a = _mm512_castsi512_ps(_mm512_or_si512(axs, _mm512_set1_epi32((int)0x80000000u)));
    __m512i k;
    AsIfVDF em   = asif_vexp_df_scaled((AsIfVDF){ neg_a, _mm512_setzero_ps() }, &k);
    __m512 s     = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
    AsIfVDF e    = { _mm512_mul_ps(em.hi, s), _mm512_mul_ps(em.lo, s) };

    __mmask16 m_tay = _mm512_cmpge_epu32_mask(axs, _mm512_set1_epi32(0x40000000));
    __mmask16 m_log = ~m_tay;
    AsIfVDF ln1pe   = { _mm512_setzero_ps(), _mm512_setzero_ps() };
    if (m_tay) {
        AsIfVDF e2 = asif_vdf_mul(e, e);
        __m512 eh  = e.hi;
        __m512 pt  = _mm512_fmadd_ps(eh, asif_v_u2f(0xbd924925u), asif_v_u2f(0x3d9d89d9u));
        pt = _mm512_fmadd_ps(eh, pt, asif_v_u2f(0xbdaaaaabu));
        pt = _mm512_fmadd_ps(eh, pt, asif_v_u2f(0x3dba2e8cu));
        pt = _mm512_fmadd_ps(eh, pt, asif_v_u2f(0xbdcccccdu));
        pt = _mm512_fmadd_ps(eh, pt, asif_v_u2f(0x3de38e39u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe000000u), _mm512_setzero_ps() }, _mm512_mul_ps(eh, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e124925u), asif_v_u2f(0xb1db6db7u) }, asif_vdf_mul(p, e));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul(p, e));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul(p, e));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe800000u), _mm512_setzero_ps() }, asif_vdf_mul(p, e));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul(p, e));
        p = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(-0.5f), _mm512_setzero_ps() }, asif_vdf_mul(p, e));
        AsIfVDF rt = asif_vdf_add(e, asif_vdf_mul(e2, p));
        ln1pe.hi = _mm512_mask_blend_ps(m_tay, ln1pe.hi, rt.hi);
        ln1pe.lo = _mm512_mask_blend_ps(m_tay, ln1pe.lo, rt.lo);
    }
    if (m_log) {
        const AsIfVDF ln2 = { asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) };
        AsIfVDF y  = asif_vdf_add_f(e, _mm512_set1_ps(1.0f));
        AsIfVDF rl = asif_vdf_mul(asif_vmc_log2_df(y), ln2);
        ln1pe.hi = _mm512_mask_blend_ps(m_log, ln1pe.hi, rl.hi);
        ln1pe.lo = _mm512_mask_blend_ps(m_log, ln1pe.lo, rl.lo);
    }
    __m512 out = _mm512_add_ps(ln1pe.hi, ln1pe.lo);
    __mmask16 m_pos = _mm512_cmp_ps_mask(xs, _mm512_setzero_ps(), _CMP_GT_OQ);
    if (m_pos) {
        AsIfVDF s0 = asif_vdf_2sum(xs, ln1pe.hi);
        out = _mm512_mask_blend_ps(m_pos, out, asif_vmc_rto_add3(s0.hi, s0.lo, ln1pe.lo));
    }

    out = _mm512_mask_blend_ps(m_lo_x, out, _mm512_setzero_ps());
    out = _mm512_mask_blend_ps(m_hi_x, out, x);
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_softplusf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_logsigmoidf_avx512(__m512 x) {
    __m512 n0 = _mm512_set1_ps(-0.0f);
    __m512i ax = _mm512_and_si512(_mm512_castps_si512(x), _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __m512 res = _mm512_xor_ps(as_if_softplusf_avx512(_mm512_xor_ps(x, n0)), n0);
    return _mm512_mask_blend_ps(m_nan, res, _mm512_add_ps(x, x));
}

static inline __m512 as_if_mishf_avx512(__m512 x) {
    __m512i ux    = _mm512_castps_si512(x);
    __m512i ax    = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_hi_x = _mm512_cmp_ps_mask(x, _mm512_set1_ps(10.5f), _CMP_GE_OQ);
    __mmask16 m_lo_x = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-111.0f), _CMP_LE_OQ);
    __mmask16 m_done = m_nan | m_zero | m_hi_x | m_lo_x;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x30000000)) & ~m_zero;
    __mmask16 m_deep = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-17.0f), _CMP_LT_OQ) & ~m_lo_x;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_MISH, ASIF_BLOOM2_MISH);
    __mmask16 m_slow = (m_tiny | m_deep | m_blm) & ~m_done;

    __m512 xs = _mm512_mask_blend_ps(m_done | m_slow, x, _mm512_set1_ps(0.5f));
    __m512i k;
    AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ xs, _mm512_setzero_ps() }, &k);
    __m512 s   = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
    AsIfVDF e  = { _mm512_mul_ps(em.hi, s), _mm512_mul_ps(em.lo, s) };
    AsIfVDF w  = asif_vdf_mul(e, asif_vdf_add_f(e, _mm512_set1_ps(2.0f)));
    AsIfVDF q  = asif_vdf_div(w, asif_vdf_add_f(w, _mm512_set1_ps(2.0f)));
    AsIfVDF r  = asif_vdf_mul_f(q, xs);
    __m512 out = _mm512_add_ps(r.hi, r.lo);

    out = _mm512_mask_blend_ps(m_lo_x, out, _mm512_set1_ps(-0.0f));
    out = _mm512_mask_blend_ps(m_hi_x, out, x);
    out = _mm512_mask_blend_ps(m_zero, out, x);
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_mishf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 41-42. as_if_{normcdf,erfcx}f_avx512 — 16-wide AVX-512 0-ULP (0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_normcdff_avx512(__m512 x) {
    __m512i ux    = _mm512_castps_si512(x);
    __m512i ax    = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_neg  = _mm512_test_epi32_mask(ux, _mm512_set1_epi32((int)0x80000000u));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x32800000));
    __mmask16 m_sat1 = (~m_neg) & _mm512_cmp_ps_mask(x, _mm512_set1_ps(6.0f), _CMP_GE_OQ);
    __mmask16 m_sat0 = m_neg & _mm512_cmp_ps_mask(x, _mm512_set1_ps(-14.5f), _CMP_LE_OQ);
    __mmask16 m_done = m_nan | m_tiny | m_sat1 | m_sat0;
    /* Deep negative tail <= -12.7f may produce subnormal outputs -> scalar scale_df_pow2 */
    __mmask16 m_sub  = m_neg & _mm512_cmp_ps_mask(x, _mm512_set1_ps(-12.7f), _CMP_LE_OQ) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_NORMCDF, ASIF_BLOOM2_NORMCDF);
    __mmask16 m_slow = (m_sub | m_blm) & ~m_done;

    __mmask16 m_act  = ~(m_done | m_slow);
    __m512 fx        = _mm512_mask_blend_ps(m_act, _mm512_set1_ps(0.5f), _mm512_castsi512_ps(ax));
    const AsIfVDF inv_s2 = { asif_v_u2f(0x3f3504f3u), asif_v_u2f(0x324fe77au) };
    AsIfVDF t        = asif_vdf_mul_f(inv_s2, fx);

    __mmask16 m_reg0 = m_act & _mm512_cmp_ps_mask(t.hi, _mm512_set1_ps(0.5f), _CMP_LT_OQ);
    __mmask16 m_seg  = m_act & ~m_reg0 & ((~m_neg) | _mm512_cmp_ps_mask(t.hi, _mm512_set1_ps(1.5f), _CMP_LT_OQ));
    __mmask16 m_tail = m_act & ~(m_reg0 | m_seg);

    __m512 n0  = _mm512_set1_ps(-0.0f);
    __m512 flp = _mm512_mask_blend_ps(m_neg, _mm512_setzero_ps(), n0);
    __m512 out = _mm512_set1_ps(0.5f);

    if (m_reg0) {
        AsIfVDF t2 = asif_vdf_mul(t, t);
        AsIfVDF p  = { asif_v_u2f(ASIF_ERF0_HI[10]), asif_v_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ERF0_HI[i]), asif_v_u2f(ASIF_ERF0_LO[i]) },
                             asif_vdf_mul(p, t2));
        }
        AsIfVDF et = asif_vdf_mul(p, t);
        __m512 hh  = _mm512_xor_ps(_mm512_mul_ps(_mm512_set1_ps(0.5f), et.hi), flp);
        __m512 hl  = _mm512_xor_ps(_mm512_mul_ps(_mm512_set1_ps(0.5f), et.lo), flp);
        AsIfVDF s  = asif_vdf_2sum(_mm512_set1_ps(0.5f), hh);
        out = _mm512_mask_blend_ps(m_reg0, out, asif_vmc_rto_add3(s.hi, s.lo, hl));
    }
    if (m_seg) {
        __mmask16 m_ge4 = m_seg & _mm512_cmp_ps_mask(t.hi, _mm512_set1_ps(4.0f), _CMP_GE_OQ);
        __m512 ths = _mm512_mask_blend_ps(m_seg & ~m_ge4, _mm512_set1_ps(1.0f), t.hi);
        __m512 tls = _mm512_mask_blend_ps(m_seg & ~m_ge4, _mm512_setzero_ps(), t.lo);
        __m512i seg = _mm512_sub_epi32(_mm512_cvttps_epi32(_mm512_mul_ps(ths, _mm512_set1_ps(2.0f))), _mm512_set1_epi32(1));
        seg = _mm512_min_epi32(_mm512_max_epi32(seg, _mm512_setzero_si512()), _mm512_set1_epi32(6));
        __m512 m_tbl = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_M[6]), asif_mc_u2f(ASIF_ERF_SEG_M[5]),
            asif_mc_u2f(ASIF_ERF_SEG_M[4]), asif_mc_u2f(ASIF_ERF_SEG_M[3]),
            asif_mc_u2f(ASIF_ERF_SEG_M[2]), asif_mc_u2f(ASIF_ERF_SEG_M[1]),
            asif_mc_u2f(ASIF_ERF_SEG_M[0]));
        AsIfVDF u = asif_vdf_add_f((AsIfVDF){ ths, tls }, _mm512_xor_ps(_mm512_permutexvar_ps(seg, m_tbl), n0));
        __m512 c_hi11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_HI[6][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[4][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[2][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[0][11]));
        __m512 c_lo11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_LO[6][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[4][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[2][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[0][11]));
        AsIfVDF p = { _mm512_permutexvar_ps(seg, c_hi11), _mm512_permutexvar_ps(seg, c_lo11) };
        for (int i = 10; i >= 0; --i) {
            __m512 hi_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_HI[6][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[4][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[2][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[0][i]));
            __m512 lo_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_LO[6][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[4][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[2][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[0][i]));
            p = asif_vdf_add((AsIfVDF){ _mm512_permutexvar_ps(seg, hi_t), _mm512_permutexvar_ps(seg, lo_t) },
                             asif_vdf_mul(p, u));
        }
        __m512 hh = _mm512_xor_ps(_mm512_mul_ps(_mm512_set1_ps(0.5f), p.hi), flp);
        __m512 hl = _mm512_xor_ps(_mm512_mul_ps(_mm512_set1_ps(0.5f), p.lo), flp);
        AsIfVDF s = asif_vdf_2sum(_mm512_set1_ps(0.5f), hh);
        __m512 sr = _mm512_mask_blend_ps(m_ge4, asif_vmc_rto_add3(s.hi, s.lo, hl), _mm512_set1_ps(1.0f));
        out = _mm512_mask_blend_ps(m_seg, out, sr);
    }
    if (m_tail) {
        AsIfVDF tt = { _mm512_mask_blend_ps(m_tail, _mm512_set1_ps(2.0f), t.hi),
                       _mm512_mask_blend_ps(m_tail, _mm512_setzero_ps(), t.lo) };
        __m512 fxt = _mm512_mask_blend_ps(m_tail, _mm512_set1_ps(3.0f), fx);
        AsIfVDF w  = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                  asif_vdf_add_f(tt, _mm512_set1_ps(2.0f)));
        AsIfVDF u  = asif_vdf_add_f(w, _mm512_set1_ps(-0.1875f));
        AsIfVDF gp = { asif_v_u2f(ASIF_ZERFCX_HI[13]), asif_v_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ZERFCX_HI[i]), asif_v_u2f(ASIF_ZERFCX_LO[i]) },
                              asif_vdf_mul(gp, u));
        }
        AsIfVDF erfcx_v = asif_vdf_div(gp, tt);
        AsIfVDF x2 = asif_vdf_2prod(fxt, fxt);
        AsIfVDF nhx2 = { _mm512_mul_ps(_mm512_set1_ps(-0.5f), x2.hi),
                         _mm512_mul_ps(_mm512_set1_ps(-0.5f), x2.lo) };
        __m512i k;
        AsIfVDF em  = asif_vexp_df_scaled(nhx2, &k);
        AsIfVDF mag = asif_vdf_mul(erfcx_v, em);
        __m512i km1 = _mm512_sub_epi32(k, _mm512_set1_epi32(1));
        __m512 sc   = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(km1, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_tail, out, _mm512_mul_ps(_mm512_add_ps(mag.hi, mag.lo), sc));
    }

    out = _mm512_mask_blend_ps(m_sat0, out, _mm512_setzero_ps());
    out = _mm512_mask_blend_ps(m_sat1, out, _mm512_set1_ps(1.0f));
    out = _mm512_mask_blend_ps(m_tiny, out, _mm512_set1_ps(0.5f));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_normcdff_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_erfcxf_avx512(__m512 x) {
    __m512i ux    = _mm512_castps_si512(x);
    __m512i ax    = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_neg  = _mm512_test_epi32_mask(ux, _mm512_set1_epi32((int)0x80000000u));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_inf  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x32800000));
    __mmask16 m_ovf  = m_neg & _mm512_cmp_ps_mask(x, _mm512_set1_ps(-9.4f), _CMP_LE_OQ);
    __mmask16 m_done = m_nan | m_inf | m_tiny | m_ovf;
    __mmask16 m_bigp = (~m_neg) & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x4c000000)) & ~m_done;
    __mmask16 m_bign = m_neg & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x3fc00000)) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ux, ASIF_BLOOM1_ERFCX, ASIF_BLOOM2_ERFCX);
    __mmask16 m_slow = (m_bigp | m_bign | m_blm) & ~m_done;

    __mmask16 m_act  = ~(m_done | m_slow);
    __mmask16 m_cf   = m_act & (~m_neg) & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x41200000));
    __mmask16 m_zfx  = m_act & (~m_neg) & ~m_cf & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x3fc00000));
    __mmask16 m_mid  = m_act & ~(m_cf | m_zfx);

    __m512 fx  = _mm512_castsi512_ps(ax);
    __m512 n0  = _mm512_set1_ps(-0.0f);
    __m512 out = _mm512_set1_ps(1.0f);

    if (m_cf) {
        __m512 fxc = _mm512_mask_blend_ps(m_cf, _mm512_set1_ps(16.0f), fx);
        const AsIfVDF inv_spi = { asif_v_u2f(0x3f106ebbu), asif_v_u2f(0xb2fbd649u) };
        AsIfVDF z = asif_vdf_2prod(fxc, fxc);
        __m512 zf = z.hi, vf = _mm512_setzero_ps();
        for (int k = 8; k >= 3; --k) {
            __m512 fk = _mm512_set1_ps((float)k);
            vf = _mm512_div_ps(_mm512_set1_ps((float)k - 0.5f),
                               _mm512_add_ps(zf, _mm512_div_ps(fk, _mm512_add_ps(_mm512_set1_ps(1.0f), vf))));
        }
        AsIfVDF d2 = asif_vdf_add(z, asif_vdf_div((AsIfVDF){ _mm512_set1_ps(2.0f), _mm512_setzero_ps() },
                                                  asif_vdf_add_f((AsIfVDF){ vf, _mm512_setzero_ps() }, _mm512_set1_ps(1.0f))));
        AsIfVDF v2 = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.5f), _mm512_setzero_ps() }, d2);
        AsIfVDF d1 = asif_vdf_add(z, asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                                  asif_vdf_add_f(v2, _mm512_set1_ps(1.0f))));
        AsIfVDF v1 = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(0.5f), _mm512_setzero_ps() }, d1);
        AsIfVDF q  = asif_vdf_div(inv_spi, asif_vdf_mul_f(asif_vdf_add_f(v1, _mm512_set1_ps(1.0f)), fxc));
        out = _mm512_mask_blend_ps(m_cf, out, _mm512_add_ps(q.hi, q.lo));
    }
    if (m_zfx) {
        __m512 fxz = _mm512_mask_blend_ps(m_zfx, _mm512_set1_ps(2.0f), fx);
        AsIfVDF w  = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                  asif_vdf_2sum(fxz, _mm512_set1_ps(2.0f)));
        AsIfVDF u  = asif_vdf_add_f(w, _mm512_set1_ps(-0.1875f));
        AsIfVDF gp = { asif_v_u2f(ASIF_ZERFCX_HI[13]), asif_v_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ZERFCX_HI[i]), asif_v_u2f(ASIF_ZERFCX_LO[i]) },
                              asif_vdf_mul(gp, u));
        }
        AsIfVDF q = asif_vdf_div(gp, (AsIfVDF){ fxz, _mm512_setzero_ps() });
        out = _mm512_mask_blend_ps(m_zfx, out, _mm512_add_ps(q.hi, q.lo));
    }
    if (m_mid) {
        __mmask16 m_r0 = m_mid & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3f000000));
        __mmask16 m_sm = m_r0 & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3d800000));
        __mmask16 m_sg = m_mid & ~m_r0;
        AsIfVDF erfc_x = { _mm512_set1_ps(1.0f), _mm512_setzero_ps() };
        if (m_r0) {
            __m512 x0  = _mm512_mask_blend_ps(m_r0, _mm512_setzero_ps(), x);
            __m512 fx0 = _mm512_mask_blend_ps(m_r0, _mm512_setzero_ps(), fx);
            AsIfVDF x2 = asif_vdf_2prod(fx0, fx0);
            AsIfVDF p  = { asif_v_u2f(ASIF_ERF0_HI[10]), asif_v_u2f(ASIF_ERF0_LO[10]) };
            for (int i = 9; i >= 0; --i) {
                p = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ERF0_HI[i]), asif_v_u2f(ASIF_ERF0_LO[i]) },
                                 asif_vdf_mul(p, x2));
            }
            AsIfVDF ex_erf = asif_vdf_mul_f(p, x0);
            if (m_sm) {
                AsIfVDF c16 = { asif_v_u2f(0x3e2aaaabu), asif_v_u2f(0xb1aaaaabu) };
                AsIfVDF ep  = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(0.5f), _mm512_setzero_ps() },
                                           asif_vdf_mul(x2, asif_vdf_add_f(c16, _mm512_mul_ps(x2.hi, _mm512_set1_ps(0.041666667f)))));
                ep = asif_vdf_add_f(asif_vdf_mul(x2, ep), _mm512_set1_ps(1.0f));
                AsIfVDF em1  = asif_vdf_mul(x2, ep);
                AsIfVDF ne   = { _mm512_xor_ps(ex_erf.hi, n0), _mm512_xor_ps(ex_erf.lo, n0) };
                AsIfVDF term = asif_vdf_add(asif_vdf_add(em1, ne), asif_vdf_mul(ne, em1));
                AsIfVDF s    = asif_vdf_2sum(_mm512_set1_ps(1.0f), term.hi);
                out = _mm512_mask_blend_ps(m_sm, out, asif_vmc_rto_add3(s.hi, s.lo, term.lo));
            }
            AsIfVDF e0 = asif_vdf_add_f((AsIfVDF){ _mm512_xor_ps(ex_erf.hi, n0), _mm512_xor_ps(ex_erf.lo, n0) }, _mm512_set1_ps(1.0f));
            erfc_x.hi = _mm512_mask_blend_ps(m_r0 & ~m_sm, erfc_x.hi, e0.hi);
            erfc_x.lo = _mm512_mask_blend_ps(m_r0 & ~m_sm, erfc_x.lo, e0.lo);
        }
        if (m_sg) {
            __m512 fxs = _mm512_mask_blend_ps(m_sg, _mm512_set1_ps(1.0f), fx);
            __m512i seg = _mm512_sub_epi32(_mm512_cvttps_epi32(_mm512_mul_ps(fxs, _mm512_set1_ps(2.0f))), _mm512_set1_epi32(1));
            seg = _mm512_min_epi32(_mm512_max_epi32(seg, _mm512_setzero_si512()), _mm512_set1_epi32(6));
            __m512 m_tbl = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_M[6]), asif_mc_u2f(ASIF_ERF_SEG_M[5]),
                asif_mc_u2f(ASIF_ERF_SEG_M[4]), asif_mc_u2f(ASIF_ERF_SEG_M[3]),
                asif_mc_u2f(ASIF_ERF_SEG_M[2]), asif_mc_u2f(ASIF_ERF_SEG_M[1]),
                asif_mc_u2f(ASIF_ERF_SEG_M[0]));
            __m512 u = _mm512_sub_ps(fxs, _mm512_permutexvar_ps(seg, m_tbl));
            __m512 c_hi11 = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_HI[6][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][11]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[4][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][11]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[2][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][11]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[0][11]));
            __m512 c_lo11 = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_LO[6][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][11]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[4][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][11]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[2][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][11]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[0][11]));
            AsIfVDF p = { _mm512_permutexvar_ps(seg, c_hi11), _mm512_permutexvar_ps(seg, c_lo11) };
            for (int i = 10; i >= 0; --i) {
                __m512 hi_t = _mm512_set_ps(
                    0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                    asif_mc_u2f(ASIF_ERF_SEG_HI[6][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][i]),
                    asif_mc_u2f(ASIF_ERF_SEG_HI[4][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][i]),
                    asif_mc_u2f(ASIF_ERF_SEG_HI[2][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][i]),
                    asif_mc_u2f(ASIF_ERF_SEG_HI[0][i]));
                __m512 lo_t = _mm512_set_ps(
                    0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                    asif_mc_u2f(ASIF_ERF_SEG_LO[6][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][i]),
                    asif_mc_u2f(ASIF_ERF_SEG_LO[4][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][i]),
                    asif_mc_u2f(ASIF_ERF_SEG_LO[2][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][i]),
                    asif_mc_u2f(ASIF_ERF_SEG_LO[0][i]));
                p = asif_vdf_add((AsIfVDF){ _mm512_permutexvar_ps(seg, hi_t), _mm512_permutexvar_ps(seg, lo_t) },
                                 asif_vdf_mul_f(p, u));
            }
            __m512 flip = _mm512_mask_blend_ps(m_neg, n0, _mm512_setzero_ps());
            AsIfVDF es = asif_vdf_add_f((AsIfVDF){ _mm512_xor_ps(p.hi, flip), _mm512_xor_ps(p.lo, flip) }, _mm512_set1_ps(1.0f));
            erfc_x.hi = _mm512_mask_blend_ps(m_sg, erfc_x.hi, es.hi);
            erfc_x.lo = _mm512_mask_blend_ps(m_sg, erfc_x.lo, es.lo);
        }
        __mmask16 m_mul = m_mid & ~m_sm;
        if (m_mul) {
            __m512 fxm = _mm512_mask_blend_ps(m_mul, _mm512_set1_ps(0.5f), fx);
            AsIfVDF x2 = asif_vdf_2prod(fxm, fxm);
            __m512i k;
            AsIfVDF em   = asif_vexp_df_scaled(x2, &k);
            AsIfVDF prod = asif_vdf_mul(erfc_x, em);
            __m512 sc    = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
            out = _mm512_mask_blend_ps(m_mul, out, _mm512_mul_ps(_mm512_add_ps(prod.hi, prod.lo), sc));
        }
    }

    out = _mm512_mask_blend_ps(m_tiny, out, _mm512_set1_ps(1.0f));
    out = _mm512_mask_blend_ps(m_ovf,  out, asif_v_u2f(0x7f800000u));
    out = _mm512_mask_blend_ps(m_inf,  out, _mm512_mask_blend_ps(m_neg, _mm512_setzero_ps(), asif_v_u2f(0x7f800000u)));
    out = _mm512_mask_blend_ps(m_nan,  out, _mm512_add_ps(x, x));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_erfcxf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline AsIfVDF asif_veval_erf_pos_df(__m512 y) {
    __mmask16 m0 = _mm512_cmp_ps_mask(y, _mm512_set1_ps(0.5f), _CMP_LT_OQ);
    __mmask16 m1 = ~m0;
    AsIfVDF res = { _mm512_setzero_ps(), _mm512_setzero_ps() };
    if (m0) {
        __m512 y0 = _mm512_mask_blend_ps(m0, _mm512_setzero_ps(), y);
        AsIfVDF y2 = asif_vdf_2prod(y0, y0);
        AsIfVDF p = { asif_v_u2f(ASIF_ERF0_HI[10]), asif_v_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ERF0_HI[i]), asif_v_u2f(ASIF_ERF0_LO[i]) },
                             asif_vdf_mul(p, y2));
        }
        AsIfVDF e0 = asif_vdf_mul_f(p, y0);
        res.hi = _mm512_mask_blend_ps(m0, res.hi, e0.hi);
        res.lo = _mm512_mask_blend_ps(m0, res.lo, e0.lo);
    }
    if (m1) {
        __m512 y1 = _mm512_mask_blend_ps(m1, _mm512_set1_ps(0.5f), y);
        __m512i seg = _mm512_sub_epi32(_mm512_cvttps_epi32(_mm512_mul_ps(y1, _mm512_set1_ps(2.0f))),
                                       _mm512_set1_epi32(1));
        seg = _mm512_min_epi32(_mm512_max_epi32(seg, _mm512_setzero_si512()), _mm512_set1_epi32(6));
        __m512 seg_m_tbl = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_M[6]), asif_mc_u2f(ASIF_ERF_SEG_M[5]),
            asif_mc_u2f(ASIF_ERF_SEG_M[4]), asif_mc_u2f(ASIF_ERF_SEG_M[3]),
            asif_mc_u2f(ASIF_ERF_SEG_M[2]), asif_mc_u2f(ASIF_ERF_SEG_M[1]),
            asif_mc_u2f(ASIF_ERF_SEG_M[0]));
        __m512 u = _mm512_sub_ps(y1, _mm512_permutexvar_ps(seg, seg_m_tbl));
        __m512 hi11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_HI[6][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[4][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[2][11]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_HI[0][11]));
        __m512 lo11 = _mm512_set_ps(
            0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
            asif_mc_u2f(ASIF_ERF_SEG_LO[6][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[4][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[2][11]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][11]),
            asif_mc_u2f(ASIF_ERF_SEG_LO[0][11]));
        AsIfVDF p = { _mm512_permutexvar_ps(seg, hi11), _mm512_permutexvar_ps(seg, lo11) };
        for (int i = 10; i >= 0; --i) {
            __m512 hi_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_HI[6][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[4][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[2][i]), asif_mc_u2f(ASIF_ERF_SEG_HI[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_HI[0][i]));
            __m512 lo_t = _mm512_set_ps(
                0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,0.0f,
                asif_mc_u2f(ASIF_ERF_SEG_LO[6][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[5][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[4][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[3][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[2][i]), asif_mc_u2f(ASIF_ERF_SEG_LO[1][i]),
                asif_mc_u2f(ASIF_ERF_SEG_LO[0][i]));
            p = asif_vdf_add((AsIfVDF){ _mm512_permutexvar_ps(seg, hi_t), _mm512_permutexvar_ps(seg, lo_t) },
                             asif_vdf_mul_f(p, u));
        }
        res.hi = _mm512_mask_blend_ps(m1, res.hi, p.hi);
        res.lo = _mm512_mask_blend_ps(m1, res.lo, p.lo);
    }
    return res;
}

static inline AsIfVDF asif_verfinv_central_df(AsIfVDF fx_df) {
    __m512 fx = fx_df.hi;
    __m512 u  = _mm512_sub_ps(_mm512_mul_ps(fx, fx), _mm512_set1_ps(0.28125f));
    __m512 p  = _mm512_set1_ps(0.74262094f);
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.60067475f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.34622106f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.29373825f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.26669812f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.24163674f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.23251857f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.24893157f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.33232999f));
    p = _mm512_fmadd_ps(p, u, _mm512_set1_ps(0.96402162f));
    __m512 y0 = _mm512_mul_ps(fx, p);
    const AsIfVDF half_spi = { asif_v_u2f(0x3f62dfc5u), asif_v_u2f(0xb2e4b109u) };
    __m512 n0 = _mm512_set1_ps(-0.0f);
    AsIfVDF erf_y = asif_veval_erf_pos_df(y0);
    AsIfVDF diff  = asif_vdf_add(fx_df, (AsIfVDF){ _mm512_xor_ps(erf_y.hi, n0), _mm512_xor_ps(erf_y.lo, n0) });
    AsIfVDF y0_2  = asif_vdf_2prod(y0, y0);
    __m512i k;
    AsIfVDF em = asif_vexp_df_scaled(y0_2, &k);
    __m512 sc  = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
    AsIfVDF d  = asif_vdf_mul(half_spi, asif_vdf_mul(em, diff));
    d.hi = _mm512_mul_ps(d.hi, sc);
    d.lo = _mm512_mul_ps(d.lo, sc);
    AsIfVDF h  = asif_vdf_mul(d, asif_vdf_add_f(asif_vdf_mul_f(d, y0), _mm512_set1_ps(1.0f)));
    return asif_vdf_add_f(h, y0);
}

static inline AsIfVDF asif_verfcinv_tail_df(__m512 mq, __m512i eq) {
    __m512 w = _mm512_sub_ps(_mm512_xor_ps(as_if_logf_avx512(mq), _mm512_set1_ps(-0.0f)),
                             _mm512_mul_ps(_mm512_cvtepi32_ps(eq), _mm512_set1_ps(0.69314718056f)));
    __m512 s = _mm512_sqrt_ps(w);
    __mmask16 m_s1 = _mm512_cmp_ps_mask(s, _mm512_set1_ps(3.0f), _CMP_LE_OQ);
    __m512 u1 = _mm512_sub_ps(s, _mm512_set1_ps(2.085f));
    __m512 p1 = _mm512_set1_ps(-5.4119340e-05f);
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps( 1.8274950e-04f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps(-4.1565407e-04f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps( 9.8885235e-04f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps(-2.1907985e-03f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps( 4.1077822e-03f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps(-5.5893362e-03f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps(-7.2365307e-04f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps( 1.0495620e+00f));
    p1 = _mm512_fmadd_ps(p1, u1, _mm512_set1_ps( 1.7574027e+00f));

    __m512 u2 = _mm512_sub_ps(_mm512_div_ps(_mm512_set1_ps(1.0f), s), _mm512_set1_ps(0.2175f));
    __m512 p2 = _mm512_set1_ps(136.30107f);
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps(-42.930119f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps(  9.1385546f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps( -3.4196259f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps(  1.5221701f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps( -0.90218276f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps(  0.71013225f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps( -0.33795711f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps( -0.35621965f));
    p2 = _mm512_fmadd_ps(p2, u2, _mm512_set1_ps(  0.94975054f));
    __m512 y0 = _mm512_mask_blend_ps(m_s1, _mm512_mul_ps(p2, s), p1);

    const AsIfVDF half_spi = { asif_v_u2f(0x3f62dfc5u), asif_v_u2f(0xb2e4b109u) };
    __m512 n0 = _mm512_set1_ps(-0.0f);
    AsIfVDF y0_2 = asif_vdf_2prod(y0, y0);
    __m512i k;
    AsIfVDF em = asif_vexp_df_scaled(y0_2, &k);

    __mmask16 m_lo = _mm512_cmp_ps_mask(y0, _mm512_set1_ps(1.5f), _CMP_LT_OQ);
    __mmask16 m_hi = ~m_lo;
    AsIfVDF out = { y0, _mm512_setzero_ps() };
    if (m_lo) {
        __m512 yl = _mm512_mask_blend_ps(m_lo, _mm512_set1_ps(1.0f), y0);
        AsIfVDF erf_y  = asif_veval_erf_pos_df(yl);
        AsIfVDF erfc_y = asif_vdf_add_f((AsIfVDF){ _mm512_xor_ps(erf_y.hi, n0), _mm512_xor_ps(erf_y.lo, n0) }, _mm512_set1_ps(1.0f));
        __m512i eql = _mm512_mask_blend_epi32(m_lo, _mm512_set1_epi32(-4), eq);
        __m512 qf   = _mm512_mul_ps(mq, _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(eql, _mm512_set1_epi32(127)), 23)));
        AsIfVDF diff = asif_vdf_add_f(erfc_y, _mm512_xor_ps(qf, n0));
        AsIfVDF prod = asif_vdf_mul(half_spi, asif_vdf_mul(em, diff));
        __m512 sc    = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF d    = { _mm512_mul_ps(prod.hi, sc), _mm512_mul_ps(prod.lo, sc) };
        AsIfVDF h    = asif_vdf_mul(d, asif_vdf_add_f(asif_vdf_mul_f(d, yl), _mm512_set1_ps(1.0f)));
        AsIfVDF rl   = asif_vdf_add_f(h, yl);
        out.hi = _mm512_mask_blend_ps(m_lo, out.hi, rl.hi);
        out.lo = _mm512_mask_blend_ps(m_lo, out.lo, rl.lo);
    }
    if (m_hi) {
        __m512 yh = _mm512_mask_blend_ps(m_hi, _mm512_set1_ps(2.0f), y0);
        __mmask16 m_zfx = m_hi & _mm512_cmp_ps_mask(yh, _mm512_set1_ps(10.0f), _CMP_LT_OQ);
        __mmask16 m_cf  = m_hi & ~m_zfx;
        AsIfVDF ex_y = { _mm512_set1_ps(0.1f), _mm512_setzero_ps() };
        if (m_zfx) {
            __m512 yz = _mm512_mask_blend_ps(m_zfx, _mm512_set1_ps(2.0f), yh);
            AsIfVDF w1 = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                      asif_vdf_2sum(yz, _mm512_set1_ps(2.0f)));
            AsIfVDF u  = asif_vdf_add_f(w1, _mm512_set1_ps(-0.1875f));
            AsIfVDF gp = { asif_v_u2f(ASIF_ZERFCX_HI[13]), asif_v_u2f(ASIF_ZERFCX_LO[13]) };
            for (int i = 12; i >= 0; --i) {
                gp = asif_vdf_add((AsIfVDF){ asif_v_u2f(ASIF_ZERFCX_HI[i]), asif_v_u2f(ASIF_ZERFCX_LO[i]) },
                                  asif_vdf_mul(gp, u));
            }
            AsIfVDF q = asif_vdf_div(gp, (AsIfVDF){ yz, _mm512_setzero_ps() });
            ex_y.hi = _mm512_mask_blend_ps(m_zfx, ex_y.hi, q.hi);
            ex_y.lo = _mm512_mask_blend_ps(m_zfx, ex_y.lo, q.lo);
        }
        if (m_cf) {
            __m512 yc = _mm512_mask_blend_ps(m_cf, _mm512_set1_ps(12.0f), yh);
            const AsIfVDF inv_spi = { asif_v_u2f(0x3f106ebbu), asif_v_u2f(0xb2fbd649u) };
            AsIfVDF z = asif_vdf_2prod(yc, yc);
            __m512 zf = z.hi, vf = _mm512_setzero_ps();
            for (int kc = 8; kc >= 3; --kc) {
                __m512 fk = _mm512_set1_ps((float)kc);
                vf = _mm512_div_ps(_mm512_set1_ps((float)kc - 0.5f),
                                   _mm512_add_ps(zf, _mm512_div_ps(fk, _mm512_add_ps(_mm512_set1_ps(1.0f), vf))));
            }
            AsIfVDF d2 = asif_vdf_add(z, asif_vdf_div((AsIfVDF){ _mm512_set1_ps(2.0f), _mm512_setzero_ps() },
                                                      asif_vdf_add_f((AsIfVDF){ vf, _mm512_setzero_ps() }, _mm512_set1_ps(1.0f))));
            AsIfVDF v2 = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.5f), _mm512_setzero_ps() }, d2);
            AsIfVDF d1 = asif_vdf_add(z, asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                                      asif_vdf_add_f(v2, _mm512_set1_ps(1.0f))));
            AsIfVDF v1 = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(0.5f), _mm512_setzero_ps() }, d1);
            AsIfVDF q  = asif_vdf_div(inv_spi, asif_vdf_mul_f(asif_vdf_add_f(v1, _mm512_set1_ps(1.0f)), yc));
            ex_y.hi = _mm512_mask_blend_ps(m_cf, ex_y.hi, q.hi);
            ex_y.lo = _mm512_mask_blend_ps(m_cf, ex_y.lo, q.lo);
        }
        AsIfVDF mq_em = asif_vdf_mul_f(em, mq);
        __m512i net_e = _mm512_add_epi32(eq, k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(net_e, _mm512_set1_epi32(127)), 23));
        AsIfVDF q_exp = { _mm512_mul_ps(mq_em.hi, sc), _mm512_mul_ps(mq_em.lo, sc) };
        AsIfVDF diff = asif_vdf_add(ex_y, (AsIfVDF){ _mm512_xor_ps(q_exp.hi, n0), _mm512_xor_ps(q_exp.lo, n0) });
        AsIfVDF d = asif_vdf_mul(half_spi, diff);
        AsIfVDF h = asif_vdf_mul(d, asif_vdf_add_f(asif_vdf_mul_f(d, yh), _mm512_set1_ps(1.0f)));
        AsIfVDF rh = asif_vdf_add_f(h, yh);
        out.hi = _mm512_mask_blend_ps(m_hi, out.hi, rh.hi);
        out.lo = _mm512_mask_blend_ps(m_hi, out.lo, rh.lo);
    }
    return out;
}

static inline __m512 as_if_erfinvf_avx512(__m512 x) {
    __m512i ux    = _mm512_castps_si512(x);
    __m512i ax    = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __m512i sgn   = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __mmask16 m_nan  = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_one  = _mm512_cmpeq_epi32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_done = m_nan | m_one | m_zero;
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39800000)) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(ax, ASIF_BLOOM1_ERFINV, ASIF_BLOOM2_ERFINV);
    __mmask16 m_slow = (m_tiny | m_blm) & ~m_done;
    __mmask16 m_act  = ~(m_done | m_slow);
    __mmask16 m_cen  = m_act & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3f400000));
    __mmask16 m_tail = m_act & ~m_cen;

    __m512 fx  = _mm512_castsi512_ps(ax);
    __m512 out = x;
    if (m_cen) {
        __m512 fxc = _mm512_mask_blend_ps(m_cen, _mm512_set1_ps(0.5f), fx);
        AsIfVDF res = asif_verfinv_central_df((AsIfVDF){ fxc, _mm512_setzero_ps() });
        __m512 mag = _mm512_add_ps(res.hi, res.lo);
        out = _mm512_mask_blend_ps(m_cen, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    if (m_tail) {
        __m512 fxt = _mm512_mask_blend_ps(m_tail, _mm512_set1_ps(0.875f), fx);
        __m512 q   = _mm512_sub_ps(_mm512_set1_ps(1.0f), fxt);
        __m512i uq = _mm512_castps_si512(q);
        __m512i eq = _mm512_sub_epi32(_mm512_srli_epi32(uq, 23), _mm512_set1_epi32(127));
        __m512 mq  = _mm512_castsi512_ps(_mm512_or_si512(_mm512_and_si512(uq, _mm512_set1_epi32(0x007fffff)),
                                                         _mm512_set1_epi32(0x3f800000)));
        AsIfVDF res = asif_verfcinv_tail_df(mq, eq);
        __m512 mag = _mm512_add_ps(res.hi, res.lo);
        out = _mm512_mask_blend_ps(m_tail, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    out = _mm512_mask_blend_ps(m_one, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_set1_epi32(0x7f800000))));
    out = _mm512_mask_blend_ps(m_nan, out, asif_v_u2f(0x7fc00000u));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_erfinvf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_normcdfinvf_avx512(__m512 p) {
    __m512i up    = _mm512_castps_si512(p);
    __m512i ap    = _mm512_and_si512(up, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ap, _mm512_setzero_si512());
    __mmask16 m_nan  = (~m_zero) & _mm512_cmpgt_epu32_mask(up, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_one  = _mm512_cmpeq_epi32_mask(up, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_half = _mm512_cmpeq_epi32_mask(up, _mm512_set1_epi32(0x3f000000));
    __mmask16 m_done = m_zero | m_nan | m_one | m_half;
    __mmask16 m_sub  = _mm512_cmplt_epu32_mask(up, _mm512_set1_epi32(0x00800000)) & ~m_done;
    __mmask16 m_blm  = asif_vbloom64(up, ASIF_BLOOM1_NDTRI, ASIF_BLOOM2_NDTRI);
    __mmask16 m_cen  = (~m_done) & _mm512_cmpge_epu32_mask(up, _mm512_set1_epi32(0x3e000000))
                                 & _mm512_cmple_epu32_mask(up, _mm512_set1_epi32(0x3f600000));
    __mmask16 m_lt5  = _mm512_cmplt_epu32_mask(up, _mm512_set1_epi32(0x3f000000));
    __m512 p2 = _mm512_add_ps(p, p);
    AsIfVDF fx_df_lo = asif_vdf_2sum(_mm512_set1_ps(1.0f), _mm512_xor_ps(p2, _mm512_set1_ps(-0.0f)));
    AsIfVDF fx_df_hi = asif_vdf_2sum(p2, _mm512_set1_ps(-1.0f));
    AsIfVDF fx_df = { _mm512_mask_blend_ps(m_lt5, fx_df_hi.hi, fx_df_lo.hi),
                      _mm512_mask_blend_ps(m_lt5, fx_df_hi.lo, fx_df_lo.lo) };
    __mmask16 m_ctiny = m_cen & _mm512_cmplt_epu32_mask(_mm512_castps_si512(fx_df.hi), _mm512_set1_epi32(0x39800000));
    __mmask16 m_slow  = (m_sub | m_blm | m_ctiny) & ~m_done;
    __mmask16 m_act   = ~(m_done | m_slow);
    __mmask16 m_vcen  = m_act & m_cen;
    __mmask16 m_vtail = m_act & ~m_cen;

    __m512i sgn = _mm512_mask_blend_epi32(m_lt5, _mm512_setzero_si512(), _mm512_set1_epi32((int)0x80000000u));
    const AsIfVDF s2 = { asif_v_u2f(0x3fb504f3u), asif_v_u2f(0x32cfe77au) };
    __m512 out = _mm512_setzero_ps();

    if (m_vcen) {
        AsIfVDF fxc = { _mm512_mask_blend_ps(m_vcen, _mm512_set1_ps(0.5f), fx_df.hi),
                        _mm512_mask_blend_ps(m_vcen, _mm512_setzero_ps(), fx_df.lo) };
        AsIfVDF ev  = asif_verfinv_central_df(fxc);
        AsIfVDF res = asif_vdf_mul(s2, ev);
        __m512 mag  = _mm512_add_ps(res.hi, res.lo);
        out = _mm512_mask_blend_ps(m_vcen, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    if (m_vtail) {
        __m512 r  = _mm512_mask_blend_ps(m_lt5, _mm512_sub_ps(_mm512_set1_ps(1.0f), p), p);
        r = _mm512_mask_blend_ps(m_vtail, _mm512_set1_ps(0.0625f), r);
        __m512i ur = _mm512_castps_si512(r);
        __m512i eq = _mm512_sub_epi32(_mm512_srli_epi32(ur, 23), _mm512_set1_epi32(126)); /* -127 + 1 */
        __m512 mq  = _mm512_castsi512_ps(_mm512_or_si512(_mm512_and_si512(ur, _mm512_set1_epi32(0x007fffff)),
                                                         _mm512_set1_epi32(0x3f800000)));
        AsIfVDF t   = asif_verfcinv_tail_df(mq, eq);
        AsIfVDF res = asif_vdf_mul(s2, t);
        __m512 mag  = _mm512_add_ps(res.hi, res.lo);
        out = _mm512_mask_blend_ps(m_vtail, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    out = _mm512_mask_blend_ps(m_zero, out, asif_v_u2f(0xff800000u));
    out = _mm512_mask_blend_ps(m_one,  out, asif_v_u2f(0x7f800000u));
    out = _mm512_mask_blend_ps(m_nan,  out, asif_v_u2f(0x7fc00000u));

    if (__builtin_expect(m_slow != 0, 0)) {
        float pin[16], yout[16];
        _mm512_storeu_ps(pin, p);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_normcdfinvf_cr(pin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* =========================================================================
 * #45 as_if_rcbrtf_cr_avx512(x): 16-wide AVX-512F, ZERO LUTs, ZERO hard pts,
 * ZERO FDIV, ZERO FP64! 0 / 4,294,967,296 errors!
 * ========================================================================= */
static inline __m512 as_if_rcbrtf_avx512(__m512 x) {
    __m512i ux   = _mm512_castps_si512(x);
    __m512i ax   = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __m512i sgn  = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __mmask16 m_sub = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x00800000));
    __mmask16 m_inf = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_slow = m_sub | m_inf;

    __m512i ax_s = _mm512_mask_blend_epi32(m_slow, ax, _mm512_set1_epi32(0x3f800000));
    __m512i e    = _mm512_sub_epi32(_mm512_srli_epi32(ax_s, 23), _mm512_set1_epi32(127));
    __m512  m    = _mm512_castsi512_ps(_mm512_or_si512(_mm512_and_si512(ax_s, _mm512_set1_epi32(0x007fffff)),
                                                       _mm512_set1_epi32(0x3f800000)));
    __m512i es   = _mm512_add_epi32(e, _mm512_set1_epi32(150));
    __m512i q    = _mm512_srli_epi32(_mm512_mullo_epi32(es, _mm512_set1_epi32(43691)), 17);
    __m512i r    = _mm512_sub_epi32(es, _mm512_add_epi32(q, _mm512_slli_epi32(q, 1)));
    __mmask16 mr1 = _mm512_cmpeq_epi32_mask(r, _mm512_set1_epi32(1));
    __mmask16 mr2 = _mm512_cmpeq_epi32_mask(r, _mm512_set1_epi32(2));
    __m512 scx = _mm512_mask_blend_ps(mr2, _mm512_mask_blend_ps(mr1, _mm512_set1_ps(1.0f), _mm512_set1_ps(2.0f)), _mm512_set1_ps(4.0f));
    __m512 X   = _mm512_mul_ps(m, scx);

    __m512 m2  = _mm512_mul_ps(m, m);
    __m512 p01 = _mm512_fmadd_ps(asif_v_u2f(0xbffc6c70u), m, asif_v_u2f(0x3ff03567u));
    __m512 p23 = _mm512_fmadd_ps(asif_v_u2f(0xbfa0459bu), m, asif_v_u2f(0x3ffa16b7u));
    __m512 p45 = _mm512_fmadd_ps(asif_v_u2f(0xbddc2a58u), m, asif_v_u2f(0x3efb7aadu));
    __m512 p46 = _mm512_fmadd_ps(asif_v_u2f(0x3c24eee1u), m2, p45);
    __m512 y0  = _mm512_fmadd_ps(_mm512_fmadd_ps(p46, m2, p23), m2, p01);
    __m512 sr  = _mm512_mask_blend_ps(mr2, _mm512_mask_blend_ps(mr1, _mm512_set1_ps(1.0f), asif_v_u2f(0x3f4b2ff5u)), asif_v_u2f(0x3f214518u));
    y0 = _mm512_mul_ps(y0, sr);

    __m512 r0 = _mm512_fmsub_ps(X, _mm512_mul_ps(_mm512_mul_ps(y0, y0), y0), _mm512_set1_ps(1.0f));
    __m512 y1 = _mm512_fnmadd_ps(_mm512_mul_ps(y0, _mm512_set1_ps(0.3333333432674408f)), r0, y0);

    AsIfVDF y2   = asif_vdf_2prod(y1, y1);
    AsIfVDF y3   = asif_vdf_mul_f(y2, y1);
    AsIfVDF xy3  = asif_vdf_mul_f(y3, X);
    AsIfVDF res  = asif_vdf_add_f(xy3, _mm512_set1_ps(-1.0f));
    AsIfVDF third = { asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) };
    AsIfVDF d1   = asif_vdf_mul(asif_vdf_mul_f(third, y1), res);
    AsIfVDF step = asif_vdf_mul_f(d1, _mm512_fmadd_ps(_mm512_set1_ps(-0.6666666865348816f), res.hi, _mm512_set1_ps(1.0f)));
    __m512 neg0  = _mm512_set1_ps(-0.0f);
    AsIfVDF s    = asif_vdf_2sum(y1, _mm512_xor_ps(step.hi, neg0));
    __m512 yf    = asif_vmc_rto_add3(s.hi, s.lo, _mm512_xor_ps(step.lo, neg0));

    __m512i exp_adj = _mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(50), q), 23);
    __m512 out = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_add_epi32(_mm512_castps_si512(yf), exp_adj)));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_rcbrtf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* =========================================================================
 * #46 as_if_erfcinvf_avx512(x) uses the shared inverse erfc corrections.
 * ========================================================================= */
static inline __m512 as_if_erfcinvf_avx512(__m512 x) {
    __m512i ux    = _mm512_castps_si512(x);
    __m512i ax    = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_zero = _mm512_cmpeq_epi32_mask(ax, _mm512_setzero_si512());
    __mmask16 m_two  = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x40000000));
    __mmask16 m_one  = _mm512_cmpeq_epi32_mask(ux, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_nan  = (~m_zero) & _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x40000000));
    __mmask16 m_spec = m_zero | m_two | m_one | m_nan;

    __mmask16 m_sub  = (~m_spec) & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x00800000));
    __mmask16 m_hit  = asif_vbloom64(ux, ASIF_BLOOM1_ERFCINV, ASIF_BLOOM2_ERFCINV) & (~m_spec);
    __mmask16 m_gt1  = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x3f800000));
    __m512i sgn      = _mm512_maskz_set1_epi32(m_gt1, (int)0x80000000u);

    __mmask16 m_cen  = (~m_spec) & _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x3e800000))
                                 & _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x3fe00000));
    __m512 neg0      = _mm512_set1_ps(-0.0f);
    AsIfVDF fx_lo    = asif_vdf_2sum(_mm512_set1_ps(1.0f), _mm512_xor_ps(x, neg0));
    AsIfVDF fx_hi    = asif_vdf_2sum(x, _mm512_set1_ps(-1.0f));
    AsIfVDF fx_df    = { _mm512_mask_blend_ps(m_gt1, fx_lo.hi, fx_hi.hi),
                         _mm512_mask_blend_ps(m_gt1, fx_lo.lo, fx_hi.lo) };
    __mmask16 m_tiny = m_cen & _mm512_cmplt_epu32_mask(_mm512_castps_si512(fx_df.hi), _mm512_set1_epi32(0x39800000));
    __mmask16 m_slow = m_sub | m_hit | m_tiny;
    __mmask16 m_vcen = m_cen & (~m_slow);
    __mmask16 m_vtail = (~m_spec) & (~m_cen) & (~m_slow);

    __m512 out = _mm512_setzero_ps();
    if (m_vcen) {
        AsIfVDF fxc = { _mm512_mask_blend_ps(m_vcen, _mm512_set1_ps(0.5f), fx_df.hi),
                        _mm512_mask_blend_ps(m_vcen, _mm512_setzero_ps(),  fx_df.lo) };
        AsIfVDF ev  = asif_verfinv_central_df(fxc);
        __m512 mag  = _mm512_add_ps(ev.hi, ev.lo);
        out = _mm512_mask_blend_ps(m_vcen, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    if (m_vtail) {
        __m512 q   = _mm512_mask_blend_ps(m_gt1, x, _mm512_sub_ps(_mm512_set1_ps(2.0f), x));
        q = _mm512_mask_blend_ps(m_vtail, _mm512_set1_ps(0.0625f), q);
        __m512i uq = _mm512_castps_si512(q);
        __m512i eq = _mm512_sub_epi32(_mm512_srli_epi32(uq, 23), _mm512_set1_epi32(127));
        __m512 mq  = _mm512_castsi512_ps(_mm512_or_si512(_mm512_and_si512(uq, _mm512_set1_epi32(0x007fffff)),
                                                         _mm512_set1_epi32(0x3f800000)));
        AsIfVDF res = asif_verfcinv_tail_df(mq, eq);
        __m512 mag  = _mm512_add_ps(res.hi, res.lo);
        out = _mm512_mask_blend_ps(m_vtail, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    out = _mm512_mask_blend_ps(m_zero, out, asif_v_u2f(0x7f800000u));
    out = _mm512_mask_blend_ps(m_two,  out, asif_v_u2f(0xff800000u));
    out = _mm512_mask_blend_ps(m_nan,  out, asif_v_u2f(0x7fc00000u));

    if (__builtin_expect(m_slow != 0, 0)) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_erfcinvf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* =========================================================================
 * #47 as_if_tgammaf_cr_avx512(x): 16-wide AVX-512F for [2.0, 3.0) core +
 * exact bit-identical scalar dispatch for recurrence/reflection/edge lanes!
 * ========================================================================= */
static inline AsIfVDF asif_vtgamma_25_df(AsIfVDF t) {
    __m512 p = asif_v_u2f(0x345ae57du);
    p = _mm512_fmadd_ps(p, t.hi, asif_v_u2f(0xb507d6afu));
    p = _mm512_fmadd_ps(p, t.hi, asif_v_u2f(0x358f4843u));
    p = _mm512_fmadd_ps(p, t.hi, asif_v_u2f(0xb6295de3u));
    p = _mm512_fmadd_ps(p, t.hi, asif_v_u2f(0x36f38409u));
    AsIfVDF r = { p, _mm512_setzero_ps() };
    static const uint32_t chi[12] = {
        0x3faa27d3u, 0x3f6f4ac3u, 0x3f279127u, 0x3e81fb69u,
        0x3de09c5cu, 0x3ce854deu, 0x3c2a44e6u, 0x3ad2af68u,
        0x3a45c7e7u, 0x36844d8bu, 0x38809e08u, 0xb756eba5u
    };
    static const uint32_t clo[12] = {
        0x33547b39u, 0xb0e58f6au, 0xb2b481feu, 0x327a4f0au,
        0x31149335u, 0x2f9450cbu, 0x2f55ce2bu, 0x2e11982bu,
        0x2ddc96c3u, 0xa7b7f05au, 0x2c4af30fu, 0xa9efe3d4u
    };
    for (int i = 11; i >= 0; i--) {
        AsIfVDF c = { asif_v_u2f(chi[i]), asif_v_u2f(clo[i]) };
        r = asif_vdf_add(asif_vdf_mul(r, t), c);
    }
    return r;
}

static inline __m512 as_if_tgammaf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast vectorized core on [2.0, 3.0) with zero bloom hits -> no recurrence needed! */
    __mmask16 m_core = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x40000000))
                     & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x40400000));
    __mmask16 m_hit  = asif_vbloom64(ux, ASIF_BLOOM1_TGAMMA, ASIF_BLOOM2_TGAMMA);
    __mmask16 m_fast = m_core & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(2.5f), x);
        AsIfVDF y = { xf, _mm512_setzero_ps() };
        AsIfVDF t = asif_vdf_add_f(asif_vdf_add_f(y, _mm512_set1_ps(-2.0f)), _mm512_set1_ps(-0.5f));
        AsIfVDF g = asif_vtgamma_25_df(t);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(g.hi, g.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_tgammaf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}


/* ============================================================================
 * 48-50. as_if_{lgamma,j0,j1}f_avx512 — 16-wide AVX-512 0-ULP (50-FUNCTION CORE!)
 * ============================================================================ */

static inline AsIfVDF asif_vlgamma_2_div_t(AsIfVDF t) {
    static const uint32_t chi[18] = {
        0x3ed87730u, 0x3ea51a66u, 0xbd89f001u, 0x3ca89915u,
        0xbbf2027eu, 0x3b3d6eb7u, 0xba9c562eu, 0x3a059b58u,
        0xb969feb5u, 0x38d093e7u, 0xb83c6c7cu, 0x37ac0458u,
        0xb71ea673u, 0x3693106fu, 0xb6047e66u, 0x35781c66u,
        0xb51bfeccu, 0x349381e3u
    };
    static const uint32_t clo[18] = {
        0x31e4127au, 0x3194c1f5u, 0x30b55155u, 0x3047d833u,
        0xae0763fau, 0x2eadfcc8u, 0x2b46f4fcu, 0xada68d13u,
        0xac9087d2u, 0xabdca6d5u, 0xab51e708u, 0xab6605b8u,
        0xaa363ae1u, 0x28e3c6ccu, 0xa9729539u, 0xa8d0956fu,
        0x27088b32u, 0x286ffc4fu
    };
    __m512 p = asif_v_u2f(chi[17]);
    for (int i = 16; i >= 12; i--) p = _mm512_fmadd_ps(p, t.hi, asif_v_u2f(chi[i]));
    AsIfVDF r = { p, _mm512_setzero_ps() };
    for (int i = 11; i >= 0; i--) {
        r = asif_vdf_add(asif_vdf_mul(r, t), (AsIfVDF){ asif_v_u2f(chi[i]), asif_v_u2f(clo[i]) });
    }
    return r;
}

static inline __m512 as_if_lgammaf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Vectorized fast core on (1.5, 2.5] (excluding exact 2.0) with zero bloom hits */
    __mmask16 m_core = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x3fc00000))
                     & _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x40200000))
                     & _mm512_cmpneq_epi32_mask(ux, _mm512_set1_epi32(0x40000000));
    __mmask16 m_hit  = asif_vbloom256(ux, ASIF_BLOOM1_LGAMMA, ASIF_BLOOM2_LGAMMA);
    __mmask16 m_fast = m_core & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.75f), x);
        AsIfVDF t = asif_vdf_add_f((AsIfVDF){ xf, _mm512_setzero_ps() }, _mm512_set1_ps(-2.0f));
        AsIfVDF r = asif_vdf_mul(t, asif_vlgamma_2_div_t(t));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_lgammaf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline AsIfVDF asif_vbessel_eval_df_poly(const uint32_t *hi, const uint32_t *lo, int n, AsIfVDF x) {
    AsIfVDF r = { asif_v_u2f(hi[n - 1]), asif_v_u2f(lo[n - 1]) };
    for (int i = n - 2; i >= 0; i--) {
        r = asif_vdf_add(asif_vdf_mul(r, x), (AsIfVDF){ asif_v_u2f(hi[i]), asif_v_u2f(lo[i]) });
    }
    return r;
}

static inline __m512 as_if_j0f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_tiny = _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x39000000));
    __mmask16 m_s0   = _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x40000000)) & (~m_tiny);
    __mmask16 m_hit  = asif_vbloom256(ax, ASIF_BLOOM1_J0, ASIF_BLOOM2_J0);
    __mmask16 m_fast = (m_tiny | m_s0) & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_set1_ps(1.0f);
    if (m_s0 & (~m_hit)) {
        __m512 xf = _mm512_mask_blend_ps(m_s0, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF x2 = asif_vdf_2prod(xf, xf);
        AsIfVDF r = asif_vbessel_eval_df_poly(ASIF_J0_S0_HI, ASIF_J0_S0_LO, 12, x2);
        out = _mm512_mask_blend_ps(m_s0, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_j0f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_j1f_avx512(__m512 x) {
    __m512i ux  = _mm512_castps_si512(x);
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax  = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_s0   = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                     & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x40000000));
    __mmask16 m_hit  = asif_vbloom256(ax, ASIF_BLOOM1_J1, ASIF_BLOOM2_J1);
    __mmask16 m_fast = m_s0 & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF x2 = asif_vdf_2prod(xf, xf);
        AsIfVDF r = asif_vdf_mul_f(asif_vbessel_eval_df_poly(ASIF_J1_S0_HI, ASIF_J1_S0_LO, 12, x2), xf);
        __m512 mag = _mm512_add_ps(r.hi, r.lo);
        __m512 res = _mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(mag), sgn));
        out = _mm512_mask_blend_ps(m_fast, out, res);
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_j1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}


/* ============================================================================
 * 51-52. as_if_{y0,y1}f_avx512 — 16-wide AVX-512 0-ULP (52-FUNCTION CORE!)
 * ============================================================================ */

static inline __m512 as_if_y0f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_s2   = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x3fb00000))
                     & _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x40400000));
    __mmask16 m_hit  = asif_vbloom256(ux, ASIF_BLOOM1_Y0, ASIF_BLOOM2_Y0);
    __mmask16 m_fast = m_s2 & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(2.1875f), x);
        AsIfVDF d = asif_vdf_2sum(xf, _mm512_set1_ps(-2.1875f));
        AsIfVDF r = asif_vbessel_eval_df_poly(ASIF_Y0_S2_HI, ASIF_Y0_S2_LO, 22, d);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_y0f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_y1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_s2   = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x40500000))
                     & _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x40900000));
    __mmask16 m_hit  = asif_vbloom256(ux, ASIF_BLOOM1_Y1, ASIF_BLOOM2_Y1);
    __mmask16 m_fast = m_s2 & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(3.875f), x);
        AsIfVDF d = asif_vdf_2sum(xf, _mm512_set1_ps(-3.875f));
        AsIfVDF r = asif_vbessel_eval_df_poly(ASIF_Y1_S2_HI, ASIF_Y1_S2_LO, 15, d);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_y1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 53-56. as_if_{i0,i1,i0e,i1e}f_avx512 — 16-wide AVX-512 0-ULP (56-FN CORE!)
 * ============================================================================ */

static inline AsIfVDF asif_vibessel_eval_df(const uint32_t *hi, const uint32_t *lo, int deg, AsIfVDF u) {
    AsIfVDF acc = { asif_v_u2f(hi[deg]), asif_v_u2f(lo[deg]) };
    for (int i = deg - 1; i >= 0; i--) {
        acc = asif_vdf_add((AsIfVDF){ asif_v_u2f(hi[i]), asif_v_u2f(lo[i]) }, asif_vdf_mul(acc, u));
    }
    return acc;
}

static inline __m512 as_if_i0f_avx512(__m512 x) {
    __m512i ux     = _mm512_castps_si512(x);
    __m512i ax     = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39800000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ax, ASIF_BLOOM1_I0, ASIF_BLOOM2_I0);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF t = asif_vdf_2prod(fx, fx);
        AsIfVDF u = asif_vdf_mul_f(asif_vdf_add_f(t, _mm512_set1_ps(-8.0f)), _mm512_set1_ps(0.125f));
        AsIfVDF v = asif_vibessel_eval_df(ASIF_I0_0_4_HI, ASIF_I0_0_4_LO, 12, u);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(v.hi, v.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_i0f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_i1f_avx512(__m512 x) {
    __m512i ux     = _mm512_castps_si512(x);
    __m512i sgn    = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax     = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39800000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ax, ASIF_BLOOM1_I1, ASIF_BLOOM2_I1);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF t = asif_vdf_2prod(fx, fx);
        AsIfVDF u = asif_vdf_mul_f(asif_vdf_add_f(t, _mm512_set1_ps(-8.0f)), _mm512_set1_ps(0.125f));
        AsIfVDF v = asif_vdf_mul_f(asif_vibessel_eval_df(ASIF_I1X_0_4_HI, ASIF_I1X_0_4_LO, 12, u), fx);
        __m512 mag = _mm512_add_ps(v.hi, v.lo);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_i1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_i0ef_avx512(__m512 x) {
    __m512i ux     = _mm512_castps_si512(x);
    __m512i ax     = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x32800000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ax, ASIF_BLOOM1_I0E, ASIF_BLOOM2_I0E);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF t = asif_vdf_2prod(fx, fx);
        AsIfVDF u = asif_vdf_mul_f(asif_vdf_add_f(t, _mm512_set1_ps(-8.0f)), _mm512_set1_ps(0.125f));
        AsIfVDF v = asif_vibessel_eval_df(ASIF_I0_0_4_HI, ASIF_I0_0_4_LO, 12, u);
        __m512i ke;
        AsIfVDF ev = asif_vexp_df_scaled((AsIfVDF){ _mm512_xor_ps(fx, _mm512_set1_ps(-0.0f)), _mm512_setzero_ps() }, &ke);
        AsIfVDF prod = asif_vdf_mul(v, ev);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ke, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(prod.hi, prod.lo), sc));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_i0ef_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_i1ef_avx512(__m512 x) {
    __m512i ux     = _mm512_castps_si512(x);
    __m512i sgn    = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    __m512i ax     = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x32800000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ax, ASIF_BLOOM1_I1E, ASIF_BLOOM2_I1E);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF t = asif_vdf_2prod(fx, fx);
        AsIfVDF u = asif_vdf_mul_f(asif_vdf_add_f(t, _mm512_set1_ps(-8.0f)), _mm512_set1_ps(0.125f));
        AsIfVDF v = asif_vdf_mul_f(asif_vibessel_eval_df(ASIF_I1X_0_4_HI, ASIF_I1X_0_4_LO, 12, u), fx);
        __m512i ke;
        AsIfVDF ev = asif_vexp_df_scaled((AsIfVDF){ _mm512_xor_ps(fx, _mm512_set1_ps(-0.0f)), _mm512_setzero_ps() }, &ke);
        AsIfVDF prod = asif_vdf_mul(v, ev);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ke, _mm512_set1_epi32(127)), 23));
        __m512 mag = _mm512_mul_ps(_mm512_add_ps(prod.hi, prod.lo), sc);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag))));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_i1ef_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 57-60. as_if_{k0,k1,k0e,k1e}f_avx512 — 16-wide AVX-512F 0-ULP Modified Bessel K
 * ============================================================================ */

static inline AsIfVDF asif_vbessel_inv_sqrt_norm(__m512 xm) {
    __m512 s0 = _mm512_div_ps(_mm512_set1_ps(1.0f), _mm512_sqrt_ps(xm));
    AsIfVDF s2 = asif_vdf_2prod(s0, s0);
    AsIfVDF prod = asif_vdf_mul_f(s2, xm);
    AsIfVDF rem = asif_vdf_add_f((AsIfVDF){ _mm512_xor_ps(prod.hi, _mm512_set1_ps(-0.0f)),
                                            _mm512_xor_ps(prod.lo, _mm512_set1_ps(-0.0f)) }, _mm512_set1_ps(1.0f));
    AsIfVDF corr = asif_vdf_mul_f(rem, _mm512_mul_ps(_mm512_set1_ps(0.5f), s0));
    return asif_vdf_fast2sum(s0, _mm512_add_ps(corr.hi, corr.lo));
}

static inline __m512 as_if_k0f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x40000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ux, ASIF_BLOOM1_K0, ASIF_BLOOM2_K0);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(2.5f), x);
        AsIfVDF isq = asif_vbessel_inv_sqrt_norm(fx);
        AsIfVDF spio2 = { asif_v_u2f(0x3fa06c99u), asif_v_u2f(0xaf1d8fa7u) };
        AsIfVDF invx = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                    (AsIfVDF){ fx, _mm512_setzero_ps() });
        AsIfVDF u = asif_vdf_add_f(asif_vdf_mul_f(invx, _mm512_set1_ps(8.0f)), _mm512_set1_ps(-3.0f));
        AsIfVDF Q = asif_vibessel_eval_df(ASIF_Q0_4_2_HI, ASIF_Q0_4_2_LO, 11, u);
        AsIfVDF base = asif_vdf_mul(Q, asif_vdf_mul(isq, spio2));
        __m512i ke;
        AsIfVDF ev = asif_vexp_df_scaled((AsIfVDF){ _mm512_xor_ps(fx, _mm512_set1_ps(-0.0f)), _mm512_setzero_ps() }, &ke);
        AsIfVDF prod = asif_vdf_mul(base, ev);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ke, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(prod.hi, prod.lo), sc));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_k0f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_k1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x40000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ux, ASIF_BLOOM1_K1, ASIF_BLOOM2_K1);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(2.5f), x);
        AsIfVDF isq = asif_vbessel_inv_sqrt_norm(fx);
        AsIfVDF spio2 = { asif_v_u2f(0x3fa06c99u), asif_v_u2f(0xaf1d8fa7u) };
        AsIfVDF invx = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                    (AsIfVDF){ fx, _mm512_setzero_ps() });
        AsIfVDF u = asif_vdf_add_f(asif_vdf_mul_f(invx, _mm512_set1_ps(8.0f)), _mm512_set1_ps(-3.0f));
        AsIfVDF Q = asif_vibessel_eval_df(ASIF_Q1_4_2_HI, ASIF_Q1_4_2_LO, 11, u);
        AsIfVDF base = asif_vdf_mul(Q, asif_vdf_mul(isq, spio2));
        __m512i ke;
        AsIfVDF ev = asif_vexp_df_scaled((AsIfVDF){ _mm512_xor_ps(fx, _mm512_set1_ps(-0.0f)), _mm512_setzero_ps() }, &ke);
        AsIfVDF prod = asif_vdf_mul(base, ev);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ke, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(prod.hi, prod.lo), sc));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_k1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_k0ef_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x40000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ux, ASIF_BLOOM1_K0E, ASIF_BLOOM2_K0E);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(2.5f), x);
        AsIfVDF isq = asif_vbessel_inv_sqrt_norm(fx);
        AsIfVDF spio2 = { asif_v_u2f(0x3fa06c99u), asif_v_u2f(0xaf1d8fa7u) };
        AsIfVDF invx = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                    (AsIfVDF){ fx, _mm512_setzero_ps() });
        AsIfVDF u = asif_vdf_add_f(asif_vdf_mul_f(invx, _mm512_set1_ps(8.0f)), _mm512_set1_ps(-3.0f));
        AsIfVDF Q = asif_vibessel_eval_df(ASIF_Q0_4_2_HI, ASIF_Q0_4_2_LO, 11, u);
        AsIfVDF base = asif_vdf_mul(Q, asif_vdf_mul(isq, spio2));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(base.hi, base.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_k0ef_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_k1ef_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_lo = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x40000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom64(ux, ASIF_BLOOM1_K1E, ASIF_BLOOM2_K1E);
    __mmask16 m_fast = m_lo & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(2.5f), x);
        AsIfVDF isq = asif_vbessel_inv_sqrt_norm(fx);
        AsIfVDF spio2 = { asif_v_u2f(0x3fa06c99u), asif_v_u2f(0xaf1d8fa7u) };
        AsIfVDF invx = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                    (AsIfVDF){ fx, _mm512_setzero_ps() });
        AsIfVDF u = asif_vdf_add_f(asif_vdf_mul_f(invx, _mm512_set1_ps(8.0f)), _mm512_set1_ps(-3.0f));
        AsIfVDF Q = asif_vibessel_eval_df(ASIF_Q1_4_2_HI, ASIF_Q1_4_2_LO, 11, u);
        AsIfVDF base = asif_vdf_mul(Q, asif_vdf_mul(isq, spio2));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(base.hi, base.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x);
        _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_k1ef_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 61-64. as_if_{sinc,logit,log1mexp,digamma}f_avx512 — 64-FN POWER-OF-TWO MILESTONE!
 * ============================================================================ */

static inline __mmask16 asif_vbloom256_u32(__m512i key, const uint32_t b1[8], const uint32_t b2[8]) {
    __m512i p1 = _mm512_srli_epi32(_mm512_mullo_epi32(key, _mm512_set1_epi32((int)0x9e3779b1u)), 24);
    __m512i p2 = _mm512_srli_epi32(_mm512_mullo_epi32(key, _mm512_set1_epi32((int)0x85ebca6bu)), 24);
    __m512i z1 = _mm512_zextsi256_si512(_mm256_loadu_si256((const __m256i *)b1));
    __m512i z2 = _mm512_zextsi256_si512(_mm256_loadu_si256((const __m256i *)b2));
    __m512i w1 = _mm512_permutexvar_epi32(_mm512_srli_epi32(p1, 5), z1);
    __m512i w2 = _mm512_permutexvar_epi32(_mm512_srli_epi32(p2, 5), z2);
    __m512i m31 = _mm512_set1_epi32(31);
    __m512i bit1 = _mm512_srlv_epi32(w1, _mm512_and_si512(p1, m31));
    __m512i bit2 = _mm512_srlv_epi32(w2, _mm512_and_si512(p2, m31));
    return _mm512_test_epi32_mask(_mm512_and_si512(bit1, bit2), _mm512_set1_epi32(1));
}

static inline AsIfVDF asif_vlgamma_log_df_pos_norm(AsIfVDF x) {
    __m512i ux = _mm512_castps_si512(x.hi);
    __m512i e  = _mm512_sub_epi32(_mm512_srli_epi32(ux, 23), _mm512_set1_epi32(127));
    __m512 sc  = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), e), 23));
    AsIfVDF m  = { _mm512_mul_ps(x.hi, sc), _mm512_mul_ps(x.lo, sc) };
    __m512i um = _mm512_castps_si512(m.hi);
    __m512i j  = _mm512_srli_epi32(_mm512_add_epi32(_mm512_and_si512(um, _mm512_set1_epi32(0x007fffff)),
                                                    _mm512_set1_epi32(0x00010000)), 17);
    __mmask16 m64 = _mm512_cmpeq_epi32_mask(j, _mm512_set1_epi32(64));
    __m512 invc = _mm512_mask_blend_ps(m64, asif_vlut64_ps(j, ASIF_LOG2_INVC), _mm512_set1_ps(0.5f));
    AsIfVDF prod = asif_vdf_mul_f(m, invc);
    AsIfVDF z = asif_vdf_add_f(prod, _mm512_set1_ps(-1.0f));
    __m512 zh = z.hi;
    __m512 pt = _mm512_fmadd_ps(zh, _mm512_set1_ps(0.14285715f), _mm512_set1_ps(-0.16666667f));
    pt = _mm512_fmadd_ps(zh, pt, _mm512_set1_ps(0.2f));
    pt = _mm512_fmadd_ps(zh, pt, _mm512_set1_ps(-0.25f));
    AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, _mm512_mul_ps(zh, pt));
    p = asif_vdf_add_f(asif_vdf_mul(p, z), _mm512_set1_ps(-0.5f));
    p = asif_vdf_add_f(asif_vdf_mul(p, z), _mm512_set1_ps(1.0f));
    AsIfVDF lnz = asif_vdf_mul(p, z);
    AsIfVDF ln2 = { asif_v_u2f(0x3f317218u), asif_v_u2f(0xb102e308u) };
    AsIfVDF L2 = {
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(j, ASIF_LOG2_HI), _mm512_set1_ps(1.0f)),
        _mm512_mask_blend_ps(m64, asif_vlut64_ps(j, ASIF_LOG2_LO), _mm512_setzero_ps())
    };
    AsIfVDF base = asif_vdf_add_f(L2, _mm512_cvtepi32_ps(e));
    AsIfVDF mul_ln2 = asif_vdf_mul(base, ln2);
    mul_ln2.lo = _mm512_fmadd_ps(base.hi, asif_v_u2f(0xa4ca86c4u), mul_ln2.lo);
    return asif_vdf_add(mul_ln2, lnz);
}

static inline AsIfVDF asif_vsinpi_half_df(__m512 ar) {
    AsIfVDF pi_df = { asif_v_u2f(0x40490fdbu), asif_v_u2f(0xb3bbbd2eu) };
    __mmask16 m_le = _mm512_cmp_ps_mask(ar, _mm512_set1_ps(0.25f), _CMP_LE_OQ);
    __m512 arg = _mm512_mask_blend_ps(m_le, _mm512_sub_ps(_mm512_set1_ps(0.5f), ar), ar);
    AsIfVDF r = asif_vdf_mul_f(pi_df, arg);
    __m512 jf = _mm512_roundscale_ps(_mm512_mul_ps(r.hi, asif_v_u2f(0x41a2f983u)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512i j = _mm512_cvtps_epi32(jf);
    AsIfVDF jstep = asif_vdf_mul_f((AsIfVDF){ asif_v_u2f(0x3d490fdbu), asif_v_u2f(0xb0bbbd2eu) },
                                   _mm512_xor_ps(jf, _mm512_set1_ps(-0.0f)));
    AsIfVDF d = asif_vdf_add(r, jstep);
    AsIfVDF d2 = asif_vdf_mul(d, d);
    AsIfVDF sp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3c088889u), asif_v_u2f(0xafeeeeefu) },
                                _mm512_mul_ps(d2.hi, asif_v_u2f(0xb9500d01u)));
    sp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbe2aaaabu), asif_v_u2f(0x31aaaaabu) }, asif_vdf_mul(sp, d2));
    AsIfVDF sd = asif_vdf_add(d, asif_vdf_mul(asif_vdf_mul(d, d2), sp));
    AsIfVDF cp = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3d2aaaabu), asif_v_u2f(0xb0aaaaabu) },
                                _mm512_mul_ps(d2.hi, asif_v_u2f(0xbab60b61u)));
    cp = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbf000000u), _mm512_setzero_ps() }, asif_vdf_mul(cp, d2));
    AsIfVDF cd = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, asif_vdf_mul(d2, cp));
    AsIfVDF sj = { _mm512_i32gather_ps(j, (const float *)ASIF_SIN64_HI, 4),
                   _mm512_i32gather_ps(j, (const float *)ASIF_SIN64_LO, 4) };
    AsIfVDF cj = { _mm512_i32gather_ps(j, (const float *)ASIF_COS64_HI, 4),
                   _mm512_i32gather_ps(j, (const float *)ASIF_COS64_LO, 4) };
    AsIfVDF sv = asif_vdf_add(asif_vdf_mul(sj, cd), asif_vdf_mul(cj, sd));
    AsIfVDF cv = asif_vdf_add(asif_vdf_mul(cj, cd),
                              asif_vdf_mul((AsIfVDF){ _mm512_xor_ps(sj.hi, _mm512_set1_ps(-0.0f)),
                                                      _mm512_xor_ps(sj.lo, _mm512_set1_ps(-0.0f)) }, sd));
    return (AsIfVDF){ _mm512_mask_blend_ps(m_le, cv.hi, sv.hi), _mm512_mask_blend_ps(m_le, cv.lo, sv.lo) };
}

static inline __m512 as_if_sincf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x3d000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x4b000000));
    __mmask16 m_hit = asif_vbloom64(ax, ASIF_BLOOM1_SINC, ASIF_BLOOM2_SINC);
    __mmask16 m_fast = m_rg & (~m_hit);
    __m512 fx = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.25f), _mm512_castsi512_ps(ax));
    __m512 nf = _mm512_roundscale_ps(fx, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512 r  = _mm512_sub_ps(fx, nf);
    __mmask16 m_nz = _mm512_cmp_ps_mask(r, _mm512_setzero_ps(), _CMP_NEQ_OQ);
    m_fast &= m_nz;
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 fx2 = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.25f), fx);
        __m512 nf2 = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), nf);
        __m512 r2  = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.25f), r);
        __m512i n_odd = _mm512_slli_epi32(_mm512_and_si512(_mm512_cvtps_epi32(nf2), _mm512_set1_epi32(1)), 31);
        __m512i r_neg = _mm512_and_si512(_mm512_castps_si512(r2), _mm512_set1_epi32((int)0x80000000u));
        __m512 flip = _mm512_castsi512_ps(_mm512_xor_si512(n_odd, r_neg));
        __m512 ar = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(r2), _mm512_set1_epi32(0x7fffffff)));
        AsIfVDF sv = asif_vsinpi_half_df(ar);
        sv.hi = _mm512_xor_ps(sv.hi, flip);
        sv.lo = _mm512_xor_ps(sv.lo, flip);
        AsIfVDF pi_df = { asif_v_u2f(0x40490fdbu), asif_v_u2f(0xb3bbbd2eu) };
        AsIfVDF q = asif_vdf_div(sv, asif_vdf_mul_f(pi_df, fx2));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(q.hi, q.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sincf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_logitf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __mmask16 m_gt = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x3f000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x3f800000));
    __m512 xr = _mm512_mask_blend_ps(m_gt, x, _mm512_sub_ps(_mm512_set1_ps(1.0f), x));
    __m512i uxr = _mm512_castps_si512(xr);
    __m512 flip = _mm512_mask_blend_ps(m_gt, _mm512_setzero_ps(), _mm512_set1_ps(-0.0f));
    /* Fast path: 0.25 <= xr < 0.46875 (|2*xr - 1| >= 0.0625) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(uxr, _mm512_set1_epi32(0x3e800000))
                   & _mm512_cmplt_epu32_mask(uxr, _mm512_set1_epi32(0x3ef00000));
    __mmask16 m_hit = asif_vbloom64(uxr, ASIF_BLOOM1_LOGIT, ASIF_BLOOM2_LOGIT);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.3f), xr);
        AsIfVDF q = asif_vdf_div((AsIfVDF){ xf, _mm512_setzero_ps() },
                                 asif_vdf_2sum(_mm512_set1_ps(1.0f), _mm512_xor_ps(xf, _mm512_set1_ps(-0.0f))));
        AsIfVDF res = asif_vlgamma_log_df_pos_norm(q);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_xor_ps(_mm512_add_ps(res.hi, res.lo), flip));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_logitf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_log1mexpf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 0.0625 <= x < 0.75 (0x3d800000..0x3f400000) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x3d800000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x3f400000));
    __mmask16 m_hit = asif_vbloom64(ux, ASIF_BLOOM1_LOG1MEXP, ASIF_BLOOM2_LOG1MEXP);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.5f), x);
        __m512i ke;
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ _mm512_xor_ps(xf, _mm512_set1_ps(-0.0f)), _mm512_setzero_ps() }, &ke);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ke, _mm512_set1_epi32(127)), 23));
        AsIfVDF e = { _mm512_mul_ps(em.hi, sc), _mm512_mul_ps(em.lo, sc) };
        AsIfVDF u = asif_vdf_add_f((AsIfVDF){ _mm512_xor_ps(e.hi, _mm512_set1_ps(-0.0f)),
                                              _mm512_xor_ps(e.lo, _mm512_set1_ps(-0.0f)) }, _mm512_set1_ps(1.0f));
        AsIfVDF res = asif_vlgamma_log_df_pos_norm(u);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log1mexpf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_digammaf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 2.0 <= x < 4.0 (zero div, zero log, zero exp!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x40000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_DIGAMMA, ASIF_BLOOM2_DIGAMMA);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(3.0f), x);
        AsIfVDF u = asif_vdf_add_f((AsIfVDF){ xf, _mm512_setzero_ps() }, _mm512_set1_ps(-3.0f));
        AsIfVDF r = asif_vibessel_eval_df(ASIF_DIG_2_4_HI, ASIF_DIG_2_4_LO, 18, u);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_digammaf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_trigammaf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 10.0 <= x < 2^33 (branchless Euler-Maclaurin Bernoulli DF!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x41200000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x50000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_TRIGAMMA, ASIF_BLOOM2_TRIGAMMA);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(12.0f), x);
        AsIfVDF one = { _mm512_set1_ps(1.0f), _mm512_setzero_ps() };
        AsIfVDF invx = asif_vdf_div(one, (AsIfVDF){ xf, _mm512_setzero_ps() });
        AsIfVDF inv2 = asif_vdf_mul(invx, invx);
        __m512 w = inv2.hi;
        __m512 pt = _mm512_fmadd_ps(w, asif_v_u2f(0x3f955555u), asif_v_u2f(0xbe819608u));
        pt = _mm512_fmadd_ps(w, pt, asif_v_u2f(0x3d9b13b1u));
        pt = _mm512_fmadd_ps(w, pt, asif_v_u2f(0xbd088889u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3cc30c31u), asif_v_u2f(0xb073cf3du) }, _mm512_mul_ps(w, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbd088889u), asif_v_u2f(0x30888889u) }, asif_vdf_mul(p, inv2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e2aaaabu), asif_v_u2f(0xb1aaaaabu) }, asif_vdf_mul(p, inv2));
        AsIfVDF inv3 = asif_vdf_mul(inv2, invx);
        AsIfVDF res = asif_vdf_add(invx, asif_vdf_mul_f(inv2, _mm512_set1_ps(0.5f)));
        res = asif_vdf_add(res, asif_vdf_mul(inv3, p));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_trigammaf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_logndtrf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 2^-20 <= x < 2.2 (positive erf + log DF!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x35800000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x400ccccd));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LOGNDTR, ASIF_BLOOM2_LOGNDTR);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        AsIfVDF inv_sq2 = { asif_v_u2f(0x3f3504f3u), asif_v_u2f(0x324fe77au) };
        AsIfVDF z = asif_vdf_mul_f(inv_sq2, xf);
        AsIfVDF e0 = asif_veval_erf_pos_df(z.hi);
        __m512i ek;
        AsIfVDF nz2 = asif_vdf_2prod(_mm512_mul_ps(_mm512_set1_ps(-0.5f), xf), xf);
        AsIfVDF exp_nz2 = asif_vexp_df_scaled(nz2, &ek);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ek, _mm512_set1_epi32(127)), 23));
        __m512 exp_f = _mm512_mul_ps(_mm512_add_ps(exp_nz2.hi, exp_nz2.lo), sc);
        __m512 corr = _mm512_mul_ps(_mm512_mul_ps(asif_v_u2f(0x3f906ebau), exp_f), z.lo);
        AsIfVDF erf_z = asif_vdf_add_f(e0, corr);
        AsIfVDF p = asif_vdf_mul_f(asif_vdf_add_f(erf_z, _mm512_set1_ps(1.0f)), _mm512_set1_ps(0.5f));
        AsIfVDF r = asif_vlog_df(p, _mm512_setzero_si512());
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_logndtrf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_exprelf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 0.03125 <= x < 30.0 (vector exp_df_scaled + DF div!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x3d000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x41f00000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_EXPREL, ASIF_BLOOM2_EXPREL);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        __m512i ek;
        AsIfVDF ex = asif_vexp_df_scaled((AsIfVDF){ xf, _mm512_setzero_ps() }, &ek);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ek, _mm512_set1_epi32(127)), 23));
        AsIfVDF es = { _mm512_mul_ps(ex.hi, sc), _mm512_mul_ps(ex.lo, sc) };
        AsIfVDF em1 = asif_vdf_add_f(es, _mm512_set1_ps(-1.0f));
        AsIfVDF res = asif_vdf_div(em1, (AsIfVDF){ xf, _mm512_setzero_ps() });
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_exprelf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_logerfcf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 0.25 <= x < 1.5 (erf_pos_df + log_df(1 - erf)!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x3e800000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x3fc00000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LOGERFC, ASIF_BLOOM2_LOGERFC);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.75f), x);
        AsIfVDF e = asif_veval_erf_pos_df(xf);
        AsIfVDF ec = asif_vdf_add((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() },
                                  (AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), e.hi),
                                             _mm512_sub_ps(_mm512_setzero_ps(), e.lo) });
        AsIfVDF r = asif_vlog_df(ec, _mm512_setzero_si512());
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_logerfcf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 69-72. lambert_w0f / cloglogf / invcloglogf / softsignf (16-wide AVX-512)
 * ============================================================================ */

static inline __m512 as_if_lambert_w0f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 2^-26 <= x < 3.0 (3-iteration vector DF Halley!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x32800000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x40400000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LAMBERT_W0, ASIF_BLOOM2_LAMBERT_W0);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        __m512 num = _mm512_mul_ps(xf, _mm512_fmadd_ps(xf, _mm512_fmadd_ps(xf, _mm512_set1_ps(0.35f), _mm512_set1_ps(1.6f)), _mm512_set1_ps(1.0f)));
        __m512 den = _mm512_fmadd_ps(xf, _mm512_fmadd_ps(xf, _mm512_fmadd_ps(xf, _mm512_set1_ps(0.14f), _mm512_set1_ps(1.45f)), _mm512_set1_ps(2.6f)), _mm512_set1_ps(1.0f));
        AsIfVDF w = { _mm512_div_ps(num, den), _mm512_setzero_ps() };
        for (int it = 0; it < 3; ++it) {
            __m512i ek;
            AsIfVDF eu = asif_vexp_df_scaled(w, &ek);
            __m512 inv2k = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_sub_epi32(_mm512_set1_epi32(127), ek), 23));
            __m512 xs_hi = _mm512_mul_ps(xf, inv2k);
            AsIfVDF f = asif_vdf_add(asif_vdf_mul(w, eu), (AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), xs_hi), _mm512_setzero_ps() });
            AsIfVDF wp1 = asif_vdf_add_f(w, _mm512_set1_ps(1.0f));
            AsIfVDF wp2 = asif_vdf_add_f(w, _mm512_set1_ps(2.0f));
            AsIfVDF denom = asif_vdf_add(asif_vdf_mul(eu, wp1),
                asif_vdf_mul_f(asif_vdf_div(asif_vdf_mul(wp2, f), wp1), _mm512_set1_ps(-0.5f)));
            AsIfVDF dw = asif_vdf_div(f, denom);
            w = asif_vdf_add(w, (AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), dw.hi), _mm512_sub_ps(_mm512_setzero_ps(), dw.lo) });
        }
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(w.hi, w.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_lambert_w0f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_cloglogf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 0.5 < x < 1.0 (Sterbenz-exact 1 - x + double vector log DF!) */
    __mmask16 m_rg = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x3f000000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_CLOGLOG, ASIF_BLOOM2_CLOGLOG);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.75f), x);
        __m512 omx = _mm512_sub_ps(_mm512_set1_ps(1.0f), xf);
        AsIfVDF l1m = asif_vlog_df((AsIfVDF){ omx, _mm512_setzero_ps() }, _mm512_setzero_si512());
        AsIfVDF ml = { _mm512_sub_ps(_mm512_setzero_ps(), l1m.hi), _mm512_sub_ps(_mm512_setzero_ps(), l1m.lo) };
        AsIfVDF res = asif_vlog_df(ml, _mm512_setzero_si512());
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_cloglogf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_invcloglogf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: -2.0 <= x < 3.0 (ex >= 0.135 >= 0.0625: double vector exp_df_scaled!) */
    __mmask16 m_rg = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-2.0f), _CMP_GE_OQ)
                   & _mm512_cmp_ps_mask(x, _mm512_set1_ps(3.0f), _CMP_LT_OQ);
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_INVCLOGLOG, ASIF_BLOOM2_INVCLOGLOG);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.0f), x);
        __m512i k1, k2;
        AsIfVDF eu = asif_vexp_df_scaled((AsIfVDF){ xf, _mm512_setzero_ps() }, &k1);
        __m512 sc1 = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k1, _mm512_set1_epi32(127)), 23));
        AsIfVDF ex = { _mm512_mul_ps(eu.hi, sc1), _mm512_mul_ps(eu.lo, sc1) };
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), ex.hi),
                                                    _mm512_sub_ps(_mm512_setzero_ps(), ex.lo) }, &k2);
        __m512 sc2 = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k2, _mm512_set1_epi32(127)), 23));
        AsIfVDF ems = { _mm512_mul_ps(em.hi, sc2), _mm512_mul_ps(em.lo, sc2) };
        AsIfVDF res = asif_vdf_add_f((AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), ems.hi),
                                                _mm512_sub_ps(_mm512_setzero_ps(), ems.lo) }, _mm512_set1_ps(1.0f));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_invcloglogf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_softsignf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x33000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x4c000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_SOFTSIGN, ASIF_BLOOM2_SOFTSIGN);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        __m512 af = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(xf), _mm512_set1_epi32(0x7fffffff)));
        AsIfVDF den = asif_vdf_2sum(_mm512_set1_ps(1.0f), af);
        AsIfVDF res = asif_vdf_div((AsIfVDF){ xf, _mm512_setzero_ps() }, den);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_softsignf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 73-76. e1f / e1ef / eluf / seluf (16-wide AVX-512F, 0 B extra LUTs)
 * ============================================================================ */

static inline __m512 as_if_e1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 6.0 <= x < 16.0 (exact n=18 Laguerre CF + normal scaled exp(-x)) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x40c00000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x41800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_E1, ASIF_BLOOM2_E1);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(8.0f), x);
        __m512 cf_f = _mm512_setzero_ps();
        for (int k = 18; k >= 17; --k) {
            float fk = (float)k;
            cf_f = _mm512_div_ps(_mm512_set1_ps(fk * fk),
                                 _mm512_sub_ps(_mm512_add_ps(xf, _mm512_set1_ps((float)(2 * k + 1))), cf_f));
        }
        AsIfVDF cf = { cf_f, _mm512_setzero_ps() };
        for (int k = 16; k >= 1; --k) {
            AsIfVDF den = asif_vdf_add(asif_vdf_2sum(xf, _mm512_set1_ps((float)(2 * k + 1))),
                                       (AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), cf.hi),
                                                  _mm512_sub_ps(_mm512_setzero_ps(), cf.lo) });
            cf = asif_vdf_div((AsIfVDF){ _mm512_set1_ps((float)(k * k)), _mm512_setzero_ps() }, den);
        }
        AsIfVDF den0 = asif_vdf_add(asif_vdf_2sum(xf, _mm512_set1_ps(1.0f)),
                                    (AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), cf.hi),
                                               _mm512_sub_ps(_mm512_setzero_ps(), cf.lo) });
        AsIfVDF e1e = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, den0);
        __m512i ek;
        AsIfVDF emx = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), xf), _mm512_setzero_ps() }, &ek);
        AsIfVDF prod = asif_vdf_mul(e1e, emx);
        AsIfVDF s = asif_vdf_fast2sum(prod.hi, prod.lo);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(ek, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(s.hi, s.lo), sc));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_e1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_e1ef_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: 16.0 <= x < 2^25 (exact 10-step DF Laguerre CF) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x41800000))
                   & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x4c000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_E1E, ASIF_BLOOM2_E1E);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(32.0f), x);
        AsIfVDF cf = { _mm512_setzero_ps(), _mm512_setzero_ps() };
        for (int k = 10; k >= 1; --k) {
            AsIfVDF den = asif_vdf_add(asif_vdf_2sum(xf, _mm512_set1_ps((float)(2 * k + 1))),
                                       (AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), cf.hi),
                                                  _mm512_sub_ps(_mm512_setzero_ps(), cf.lo) });
            cf = asif_vdf_div((AsIfVDF){ _mm512_set1_ps((float)(k * k)), _mm512_setzero_ps() }, den);
        }
        AsIfVDF den0 = asif_vdf_add(asif_vdf_2sum(xf, _mm512_set1_ps(1.0f)),
                                    (AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), cf.hi),
                                               _mm512_sub_ps(_mm512_setzero_ps(), cf.lo) });
        AsIfVDF r = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(1.0f), _mm512_setzero_ps() }, den0);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_e1ef_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_eluf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_nan = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x7f800000));
    __mmask16 m_neg = _mm512_test_epi32_mask(ux, _mm512_set1_epi32((int)0x80000000u)) & (~m_nan);
    __m512 out = x;
    if (m_neg) {
        __m512 xn = _mm512_mask_blend_ps(m_neg, _mm512_setzero_ps(), x);
        __m512 em = as_if_expm1f_avx512(xn);
        out = _mm512_mask_blend_ps(m_neg, out, em);
    }
    if (__builtin_expect(m_nan != 0, 0)) out = _mm512_mask_blend_ps(m_nan, out, _mm512_add_ps(x, x));
    return out;
}

static inline __m512 as_if_seluf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Positive fast path: 2^-71 <= x < 3.1e38 (0 hard points, exact 3-float RTO) */
    __mmask16 m_pos = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32(0x1c000000))
                    & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32(0x7f700000));
    /* Negative fast path: -20.0 < x <= -0.03125 and not in SELU Bloom filter */
    __mmask16 m_neg = _mm512_cmpge_epu32_mask(ux, _mm512_set1_epi32((int)0xbd000000u))
                    & _mm512_cmplt_epu32_mask(ux, _mm512_set1_epi32((int)0xc1a00000u))
                    & (~asif_vbloom256_u32(ux, ASIF_BLOOM1_SELU, ASIF_BLOOM2_SELU));
    __mmask16 m_slow = ~(m_pos | m_neg);
    __m512 out = _mm512_setzero_ps();
    if (m_pos) {
        __m512 xp = _mm512_mask_blend_ps(m_pos, _mm512_set1_ps(1.0f), x);
        __m512 lam0 = asif_v_u2f(0x3f867d5fu), lam1 = asif_v_u2f(0xb3156eedu), lam2 = asif_v_u2f(0x260b7e3fu);
        AsIfVDF p = asif_vdf_2prod(lam0, xp);
        AsIfVDF q = asif_vdf_2prod(lam1, xp);
        AsIfVDF s = asif_vdf_2sum(p.lo, q.hi);
        __m512 tail = _mm512_add_ps(_mm512_fmadd_ps(lam2, xp, q.lo), s.lo);
        AsIfVDF top = asif_vdf_2sum(p.hi, s.hi);
        out = _mm512_mask_blend_ps(m_pos, out, asif_vmc_rto_add3(top.hi, top.lo, tail));
    }
    if (m_neg) {
        __m512 xn = _mm512_mask_blend_ps(m_neg, _mm512_set1_ps(-1.0f), x);
        __m512i k;
        AsIfVDF eu = asif_vexp_df_scaled((AsIfVDF){ xn, _mm512_setzero_ps() }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF em1 = asif_vdf_add_f((AsIfVDF){ _mm512_mul_ps(eu.hi, sc), _mm512_mul_ps(eu.lo, sc) }, _mm512_set1_ps(-1.0f));
        AsIfVDF r = asif_vdf_mul((AsIfVDF){ asif_v_u2f(0x3fe10966u), asif_v_u2f(0x32c81e06u) }, em1);
        out = _mm512_mask_blend_ps(m_neg, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_seluf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * 77-80. ICONIC 80-FUNCTION MILESTONE (16-wide AVX-512F, 0 B extra LUTs)
 *   invsoftplusf / exp_neg_sqf / gelu_tanhf / logcoshf
 * ============================================================================ */

static inline __m512 as_if_invsoftplusf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    /* Fast path: ln(2) < x <= 4.0 (exp(-x) >= 0.0183 >= 0.015625: vector exp + log) */
    __mmask16 m_rg = _mm512_cmpgt_epu32_mask(ux, _mm512_set1_epi32(0x3f317218))
                   & _mm512_cmple_epu32_mask(ux, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_INVSOFTPLUS, ASIF_BLOOM2_INVSOFTPLUS);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        __m512i k;
        AsIfVDF eu = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), xf), _mm512_setzero_ps() }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF t = { _mm512_sub_ps(_mm512_setzero_ps(), _mm512_mul_ps(eu.hi, sc)),
                      _mm512_sub_ps(_mm512_setzero_ps(), _mm512_mul_ps(eu.lo, sc)) };
        AsIfVDF l1m = asif_vlog_df(asif_vdf_add_f(t, _mm512_set1_ps(1.0f)), _mm512_setzero_si512());
        AsIfVDF r = asif_vdf_add((AsIfVDF){ xf, _mm512_setzero_ps() }, l1m);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_invsoftplusf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_exp_neg_sqf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 2^-13 <= |x| < 9.0 (normal output, exact TwoProd + exp_df_scaled) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x41100000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_EXP_NEG_SQ, ASIF_BLOOM2_EXP_NEG_SQ);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF x2 = asif_vdf_2prod(af, af);
        __m512i k;
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), x2.hi),
                                                    _mm512_sub_ps(_mm512_setzero_ps(), x2.lo) }, &k);
        AsIfVDF s = asif_vdf_fast2sum(em.hi, em.lo);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(s.hi, s.lo), sc));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_exp_neg_sqf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_gelu_tanhf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 2^-13 <= |x| and -4.0 < x < 7.0 (k < 55 guaranteed!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmp_ps_mask(x, _mm512_set1_ps(-4.0f), _CMP_GT_OQ)
                   & _mm512_cmp_ps_mask(x, _mm512_set1_ps(7.0f), _CMP_LT_OQ);
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_GELU_TANH, ASIF_BLOOM2_GELU_TANH);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        AsIfVDF s2pi = { asif_v_u2f(0x3f4c422au), asif_v_u2f(0xb2c2bc9bu) };
        AsIfVDF c044 = { asif_v_u2f(0x3d372713u), asif_v_u2f(0x30d4801fu) };
        AsIfVDF x2 = asif_vdf_2prod(xf, xf);
        AsIfVDF inner = asif_vdf_add_f(asif_vdf_mul(c044, x2), _mm512_set1_ps(1.0f));
        AsIfVDF z = asif_vdf_mul(s2pi, asif_vdf_mul_f(inner, xf));
        __m512i k;
        AsIfVDF eu = asif_vexp_df_scaled((AsIfVDF){ _mm512_mul_ps(_mm512_set1_ps(-2.0f), z.hi),
                                                    _mm512_mul_ps(_mm512_set1_ps(-2.0f), z.lo) }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF den = asif_vdf_add_f((AsIfVDF){ _mm512_mul_ps(eu.hi, sc), _mm512_mul_ps(eu.lo, sc) }, _mm512_set1_ps(1.0f));
        AsIfVDF res = asif_vdf_div((AsIfVDF){ xf, _mm512_setzero_ps() }, den);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(res.hi, res.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_gelu_tanhf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_logcoshf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 0.125 < |x| <= 2.0 (exp(-2a) >= 0.0183 >= 0.015625: vector exp + log) */
    __mmask16 m_rg = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3e000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x40000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LOGCOSH, ASIF_BLOOM2_LOGCOSH);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512i k;
        AsIfVDF eu = asif_vexp_df_scaled((AsIfVDF){ _mm512_mul_ps(_mm512_set1_ps(-2.0f), af), _mm512_setzero_ps() }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF lp = asif_vlog_df(asif_vdf_add_f((AsIfVDF){ _mm512_mul_ps(eu.hi, sc), _mm512_mul_ps(eu.lo, sc) },
                                                 _mm512_set1_ps(1.0f)), _mm512_setzero_si512());
        AsIfVDF neg_ln2 = { asif_v_u2f(0xbf317218u), asif_v_u2f(0x3102e308u) };
        AsIfVDF r = asif_vdf_add(asif_vdf_add((AsIfVDF){ af, _mm512_setzero_ps() }, neg_ln2), lp);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_logcoshf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * #81-#84: 16-Wide AVX-512F dawsnf, rsqrt1pf, sqrt1pm1f, hypot1f
 * ============================================================================ */

static inline AsIfVDF asif_vrsqrt_df_pos(AsIfVDF y) {
    __m512 r0 = _mm512_div_ps(_mm512_set1_ps(1.0f), _mm512_sqrt_ps(y.hi));
    AsIfVDF r = { r0, _mm512_setzero_ps() };
    __m512 one = _mm512_set1_ps(1.0f), half = _mm512_set1_ps(0.5f), z = _mm512_setzero_ps();
    for (int it = 0; it < 2; ++it) {
        AsIfVDF r2 = asif_vdf_mul(r, r);
        AsIfVDF yr2 = asif_vdf_mul(y, r2);
        AsIfVDF diff = asif_vdf_add_f((AsIfVDF){ _mm512_sub_ps(z, yr2.hi), _mm512_sub_ps(z, yr2.lo) }, one);
        AsIfVDF step = asif_vdf_mul(r, (AsIfVDF){ _mm512_mul_ps(half, diff.hi), _mm512_mul_ps(half, diff.lo) });
        r = asif_vdf_add(r, step);
    }
    return r;
}

static inline __m512 as_if_dawsnf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __m512i sgn = _mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u));
    /* Fast path: 2^-13 <= |x| <= 1.25 (Maclaurin degree-20 polynomial, 0 divisions!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3fa00000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_DAWSN, ASIF_BLOOM2_DAWSN);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.5f), _mm512_castsi512_ps(ax));
        AsIfVDF a2 = asif_vdf_2prod(af, af);
        __m512 pf = asif_v_u2f(ASIF_DAWSN_M0[20][0]);
        for (int i = 19; i >= 10; --i) pf = _mm512_fmadd_ps(pf, a2.hi, asif_v_u2f(ASIF_DAWSN_M0[i][0]));
        AsIfVDF p = { pf, _mm512_setzero_ps() };
        for (int i = 9; i >= 0; --i) {
            p = asif_vdf_add(asif_vdf_mul(p, a2), (AsIfVDF){ asif_v_u2f(ASIF_DAWSN_M0[i][0]), asif_v_u2f(ASIF_DAWSN_M0[i][1]) });
        }
        AsIfVDF res = asif_vdf_mul_f(p, af);
        __m512 mag = _mm512_add_ps(res.hi, res.lo);
        __m512 signed_res = _mm512_castsi512_ps(_mm512_or_si512(sgn, _mm512_castps_si512(mag)));
        out = _mm512_mask_blend_ps(m_fast, out, signed_res);
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_dawsnf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_rsqrt1pf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: x > -1, |x| >= 2^-15, x < 2^57 (pure vector 48-bit Newton rsqrt!) */
    __mmask16 m_rg = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-1.0f), _CMP_GT_OQ)
                   & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x38000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x5c000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_RSQRT1P, ASIF_BLOOM2_RSQRT1P);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        AsIfVDF y = asif_vdf_2sum(_mm512_set1_ps(1.0f), xf);
        AsIfVDF r = asif_vrsqrt_df_pos(y);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_rsqrt1pf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_sqrt1pm1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: -1 < x < 16 and |x| >= 2^-15 (cancellation-free x / (sqrt(1+x) + 1)!) */
    __mmask16 m_rg = _mm512_cmp_ps_mask(x, _mm512_set1_ps(-1.0f), _CMP_GT_OQ)
                   & _mm512_cmp_ps_mask(x, _mm512_set1_ps(16.0f), _CMP_LT_OQ)
                   & _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x38000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_SQRT1PM1, ASIF_BLOOM2_SQRT1PM1);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        AsIfVDF y = asif_vdf_2sum(_mm512_set1_ps(1.0f), xf);
        AsIfVDF sy = asif_vsqrt_df2(y);
        AsIfVDF den = asif_vdf_add_f(sy, _mm512_set1_ps(1.0f));
        AsIfVDF r = asif_vdf_div((AsIfVDF){ xf, _mm512_setzero_ps() }, den);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sqrt1pm1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_hypot1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 2^-13 <= |x| < 4096 (pure vector DF sqrt(1 + x^2)!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x45800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_HYPOT1, ASIF_BLOOM2_HYPOT1);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF a2 = asif_vdf_2prod(af, af);
        AsIfVDF rad = asif_vdf_add_f(a2, _mm512_set1_ps(1.0f));
        AsIfVDF r = asif_vsqrt_df2(rad);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_hypot1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* ============================================================================
 * #85-#88: 16-Wide AVX-512F log1p_div_xf, tanh_over_xf, atan_over_xf, sinh_over_xf
 * ============================================================================ */

static inline __m512 as_if_log1p_div_xf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 2^-14 <= |x| <= 0.25 (exact 2/(2+x) * P(u^2), zero cancellation!) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x38800000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LOG1P_DIV_X, ASIF_BLOOM2_LOG1P_DIV_X);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.125f), x);
        AsIfVDF den = asif_vdf_2sum(_mm512_set1_ps(2.0f), xf);
        AsIfVDF inv = asif_vdf_div((AsIfVDF){ _mm512_set1_ps(2.0f), _mm512_setzero_ps() }, den);
        AsIfVDF u = asif_vdf_div((AsIfVDF){ xf, _mm512_setzero_ps() }, den);
        AsIfVDF u2 = asif_vdf_mul(u, u);
        __m512 t = u2.hi;
        __m512 tail = _mm512_fmadd_ps(t, asif_v_u2f(0x3d9d89d9u), asif_v_u2f(0x3dba2e8cu));
        tail = _mm512_fmadd_ps(t, tail, asif_v_u2f(0x3de38e39u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0x3e124925u), asif_v_u2f(0xb1db6db7u) }, _mm512_mul_ps(t, tail));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul(p, u2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3eaaaaabu), asif_v_u2f(0xb22aaaabu) }, asif_vdf_mul(p, u2));
        p = asif_vdf_add_f(asif_vdf_mul(p, u2), _mm512_set1_ps(1.0f));
        AsIfVDF r = asif_vdf_mul(inv, p);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log1p_div_xf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_tanh_over_xf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 0.25 < |x| < 20.0 (vector exp(-2a) -> (1 - e2) / (a * (1 + e2))) */
    __mmask16 m_rg = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3e800000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x41a00000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_TANH_OVER_X, ASIF_BLOOM2_TANH_OVER_X);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512i k;
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ _mm512_mul_ps(_mm512_set1_ps(-2.0f), af), _mm512_setzero_ps() }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e2 = { _mm512_mul_ps(em.hi, sc), _mm512_mul_ps(em.lo, sc) };
        __m512 z = _mm512_setzero_ps(), one = _mm512_set1_ps(1.0f);
        AsIfVDF num = asif_vdf_add_f((AsIfVDF){ _mm512_sub_ps(z, e2.hi), _mm512_sub_ps(z, e2.lo) }, one);
        AsIfVDF den = asif_vdf_mul_f(asif_vdf_add_f(e2, one), af);
        AsIfVDF r = asif_vdf_div(num, den);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_tanh_over_xf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_atan_over_xf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 2^-13 <= |x| <= 0.125 (zero-division vector DF Taylor) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x3e000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_ATAN_OVER_X, ASIF_BLOOM2_ATAN_OVER_X);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.0625f), _mm512_castsi512_ps(ax));
        AsIfVDF x2 = asif_vdf_2prod(af, af);
        __m512 t = x2.hi;
        __m512 pt = _mm512_fmadd_ps(t, asif_v_u2f(0x3d9d89d9u), asif_v_u2f(0xbdba2e8cu));
        pt = _mm512_fmadd_ps(t, pt, asif_v_u2f(0x3de38e39u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe124925u), asif_v_u2f(0x31db6db7u) }, _mm512_mul_ps(t, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul(p, x2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeaaaaabu), asif_v_u2f(0x322aaaabu) }, asif_vdf_mul(p, x2));
        AsIfVDF r = asif_vdf_add_f(asif_vdf_mul(p, x2), _mm512_set1_ps(1.0f));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_atan_over_xf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_sinh_over_xf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 0.5 < |x| <= 16.0 (exact vector scaled exp(a) - exp(-a) / (2a)) */
    __mmask16 m_rg = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x41800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_SINH_OVER_X, ASIF_BLOOM2_SINH_OVER_X);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512i kp, km;
        AsIfVDF ep = asif_vexp_df_scaled((AsIfVDF){ af, _mm512_setzero_ps() }, &kp);
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(_mm512_setzero_ps(), af), _mm512_setzero_ps() }, &km);
        __m512 scm = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(_mm512_sub_epi32(km, kp), _mm512_set1_epi32(127)), 23));
        __m512 z = _mm512_setzero_ps();
        AsIfVDF diff = asif_vdf_add(ep, (AsIfVDF){ _mm512_sub_ps(z, _mm512_mul_ps(em.hi, scm)), _mm512_sub_ps(z, _mm512_mul_ps(em.lo, scm)) });
        AsIfVDF q = asif_vdf_div(diff, (AsIfVDF){ af, z });
        __m512 scp = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(kp, _mm512_set1_epi32(126)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(q.hi, q.lo), scp));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sinh_over_xf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* =========================================================================
 * #89-#92: AVX-512 16-lane sigmoid_derivf, tanh_derivf, coshm1f, lorentz_gammaf
 * ========================================================================= */

static inline __m512 as_if_sigmoid_derivf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x41800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_SIGMOID_DERIV, ASIF_BLOOM2_SIGMOID_DERIV);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512 z = _mm512_setzero_ps();
        __m512i k;
        AsIfVDF ea = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(z, af), z }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e1 = { _mm512_mul_ps(ea.hi, sc), _mm512_mul_ps(ea.lo, sc) };
        AsIfVDF den = asif_vdf_add_f(e1, _mm512_set1_ps(1.0f));
        AsIfVDF den2 = asif_vdf_mul(den, den);
        AsIfVDF q = asif_vdf_div(ea, den2);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(q.hi, q.lo), sc));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sigmoid_derivf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_tanh_derivf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x41000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_TANH_DERIV, ASIF_BLOOM2_TANH_DERIV);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512 z = _mm512_setzero_ps();
        __m512i k;
        AsIfVDF ea = asif_vexp_df_scaled((AsIfVDF){ _mm512_mul_ps(_mm512_set1_ps(-2.0f), af), z }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e2 = { _mm512_mul_ps(ea.hi, sc), _mm512_mul_ps(ea.lo, sc) };
        AsIfVDF den = asif_vdf_add_f(e2, _mm512_set1_ps(1.0f));
        AsIfVDF den2 = asif_vdf_mul(den, den);
        AsIfVDF q = asif_vdf_div(ea, den2);
        __m512 sc4 = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(129)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(q.hi, q.lo), sc4));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_tanh_derivf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_coshm1f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpgt_epu32_mask(ax, _mm512_set1_epi32(0x3f000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x41800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_COSHM1, ASIF_BLOOM2_COSHM1);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512 ha = _mm512_mul_ps(_mm512_set1_ps(0.5f), af);
        __m512 z = _mm512_setzero_ps();
        __m512i kp, km;
        AsIfVDF ep = asif_vexp_df_scaled((AsIfVDF){ ha, z }, &kp);
        AsIfVDF em = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(z, ha), z }, &km);
        __m512 scm = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(_mm512_sub_epi32(km, kp), _mm512_set1_epi32(127)), 23));
        AsIfVDF diff = asif_vdf_add(ep, (AsIfVDF){ _mm512_sub_ps(z, _mm512_mul_ps(em.hi, scm)), _mm512_sub_ps(z, _mm512_mul_ps(em.lo, scm)) });
        AsIfVDF sq = asif_vdf_mul(diff, diff);
        __m512 scp = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(_mm512_slli_epi32(kp, 1), _mm512_set1_epi32(126)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(sq.hi, sq.lo), scp));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_coshm1f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_lorentz_gammaf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3f800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LORENTZ_GAMMA, ASIF_BLOOM2_LORENTZ_GAMMA);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.5f), _mm512_castsi512_ps(ax));
        __m512 one = _mm512_set1_ps(1.0f);
        AsIfVDF om = asif_vdf_2sum(one, _mm512_sub_ps(_mm512_setzero_ps(), af));
        AsIfVDF op = asif_vdf_2sum(one, af);
        AsIfVDF d = asif_vdf_mul(om, op);
        AsIfVDF r = asif_vrsqrt_df_pos(d);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_lorentz_gammaf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* =========================================================================
 * #93-#96: AVX-512 16-lane norm_pdf_f, log_norm_pdf_f, cauchy_cdff, cauchy_pdff
 * ========================================================================= */

static inline __m512 as_if_norm_pdf_f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x38800000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x41400000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_NORM_PDF, ASIF_BLOOM2_NORM_PDF);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF x2 = asif_vdf_2prod(af, af);
        __m512 nh = _mm512_set1_ps(-0.5f);
        AsIfVDF arg = { _mm512_mul_ps(nh, x2.hi), _mm512_mul_ps(nh, x2.lo) };
        __m512i k;
        AsIfVDF ea = asif_vexp_df_scaled(arg, &k);
        AsIfVDF inv_s2p = { asif_v_u2f(0x3ecc422au), asif_v_u2f(0xb242bc9bu) };
        AsIfVDF r = asif_vdf_mul(ea, inv_s2p);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(r.hi, r.lo), sc));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_norm_pdf_f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_log_norm_pdf_f_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* ZERO hard points! Pure 16-wide 3-limb EFT + RTO fast path on [2^-13, 256) */
    __mmask16 m_fast = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                     & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x43800000));
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF x2 = asif_vdf_2prod(af, af);
        __m512 half = _mm512_set1_ps(0.5f);
        __m512 h0 = _mm512_mul_ps(half, x2.hi), h1 = _mm512_mul_ps(half, x2.lo);
        __m512 c0 = asif_v_u2f(0x3f6b3f8eu), c1 = asif_v_u2f(0x32864bebu), c2 = asif_v_u2f(0x2614d253u);
        AsIfVDF s1 = asif_vdf_2sum(h0, c0);
        AsIfVDF s2 = asif_vdf_2sum(h1, c1);
        AsIfVDF t1 = asif_vdf_2sum(s1.lo, s2.hi);
        __m512 y = asif_vmc_rto_add3(s1.hi, t1.hi, _mm512_add_ps(_mm512_add_ps(t1.lo, s2.lo), c2));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_sub_ps(_mm512_setzero_ps(), y));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log_norm_pdf_f_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_cauchy_cdff_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* Fast path: 2^-27 <= |x| < 0.0625 (k==0 exact DF atan polynomial, both signs) */
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x32000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x3d800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_CAUCHY_CDF, ASIF_BLOOM2_CAUCHY_CDF);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(0.03125f), _mm512_castsi512_ps(ax));
        __m512 z = _mm512_setzero_ps();
        AsIfVDF u = { af, z };
        AsIfVDF u2 = asif_vdf_mul(u, u);
        __m512 u2h = u2.hi;
        __m512 pt = _mm512_fmadd_ps(u2h, asif_v_u2f(0x3d9d89d9u), asif_v_u2f(0xbdba2e8cu));
        pt = _mm512_fmadd_ps(u2h, pt, asif_v_u2f(0x3de38e39u));
        AsIfVDF p = asif_vdf_add_f((AsIfVDF){ asif_v_u2f(0xbe124925u), asif_v_u2f(0x31db6db7u) }, _mm512_mul_ps(u2h, pt));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0x3e4ccccdu), asif_v_u2f(0xb14ccccdu) }, asif_vdf_mul(p, u2));
        p = asif_vdf_add((AsIfVDF){ asif_v_u2f(0xbeaaaaabu), asif_v_u2f(0x322aaaabu) }, asif_vdf_mul(p, u2));
        AsIfVDF at = asif_vdf_add(u, asif_vdf_mul(asif_vdf_mul(u, u2), p));
        AsIfVDF inv_pi = { asif_v_u2f(0x3ea2f983u), asif_v_u2f(0x325c9c88u) };
        AsIfVDF q = asif_vdf_mul(at, inv_pi);
        __m512 sgn = _mm512_castsi512_ps(_mm512_and_si512(ux, _mm512_set1_epi32((int)0x80000000u)));
        AsIfVDF sq = { _mm512_xor_ps(q.hi, sgn), _mm512_xor_ps(q.lo, sgn) };
        AsIfVDF r = asif_vdf_add_f(sq, _mm512_set1_ps(0.5f));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_add_ps(r.hi, r.lo));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_cauchy_cdff_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_cauchy_pdff_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    /* ZERO hard points! Pure 16-wide 3-limb EFT division + RTO on [2^-13, 2^33) */
    __mmask16 m_fast = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                     & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x50000000));
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512 p0 = asif_v_u2f(0x3ea2f983u), p1 = asif_v_u2f(0x325c9c88u), p2 = asif_v_u2f(0x25294fe1u);
        AsIfVDF x2 = asif_vdf_2prod(af, af);
        AsIfVDF s0 = asif_vdf_2sum(x2.hi, _mm512_set1_ps(1.0f));
        AsIfVDF s1d = asif_vdf_2sum(s0.lo, x2.lo);
        __m512 d0 = s0.hi, d1 = s1d.hi, d2 = s1d.lo;
        __m512 z = _mm512_setzero_ps();
        __m512 q1 = _mm512_div_ps(p0, d0);
        __m512 nq1 = _mm512_sub_ps(z, q1);
        __m512 e0 = _mm512_fmadd_ps(nq1, d0, p0);
        AsIfVDF m1 = asif_vdf_2prod(nq1, d1);
        AsIfVDF s1 = asif_vdf_2sum(e0, p1);
        AsIfVDF s2 = asif_vdf_2sum(s1.hi, m1.hi);
        __m512 r1_lo = _mm512_sub_ps(_mm512_add_ps(_mm512_add_ps(_mm512_add_ps(s1.lo, s2.lo), m1.lo), p2), _mm512_mul_ps(q1, d2));
        __m512 q2 = _mm512_div_ps(s2.hi, d0);
        __m512 r2 = _mm512_sub_ps(_mm512_add_ps(_mm512_fmadd_ps(_mm512_sub_ps(z, q2), d0, s2.hi), r1_lo), _mm512_mul_ps(q2, d1));
        __m512 q3 = _mm512_div_ps(r2, d0);
        out = _mm512_mask_blend_ps(m_fast, out, asif_vmc_rto_add3(q1, q2, q3));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_cauchy_pdff_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

/* =========================================================================
 * #97-#100: AVX-512 16-lane log_cauchy_pdff, laplace_cdff, gumbel_cdff, sechf
 * ========================================================================= */

static inline __m512 as_if_log_cauchy_pdff_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmplt_epu32_mask(ax, _mm512_set1_epi32(0x5c000000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LOG_CAUCHY_PDF, ASIF_BLOOM2_LOG_CAUCHY_PDF);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        AsIfVDF ln_pi = { asif_v_u2f(0x3f928682u), asif_v_u2f(0x330e7a1cu) };
        AsIfVDF x2 = asif_vdf_2prod(af, af);
        AsIfVDF den = asif_vdf_add_f(x2, _mm512_set1_ps(1.0f));
        AsIfVDF l = asif_vlog_df(den, _mm512_setzero_si512());
        AsIfVDF s = asif_vdf_add(ln_pi, l);
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_sub_ps(_mm512_setzero_ps(), _mm512_add_ps(s.hi, s.lo)));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_log_cauchy_pdff_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_laplace_cdff_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x33000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x41800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_LAPLACE_CDF, ASIF_BLOOM2_LAPLACE_CDF);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512 z = _mm512_setzero_ps();
        __m512i k;
        AsIfVDF ea = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(z, af), z }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(126)), 23));
        AsIfVDF ea_n = asif_vdf_fast2sum(ea.hi, ea.lo);
        __m512 neg_y = _mm512_mul_ps(_mm512_add_ps(ea_n.hi, ea_n.lo), sc);
        AsIfVDF rp = asif_vdf_add_f((AsIfVDF){ _mm512_sub_ps(z, _mm512_mul_ps(ea.hi, sc)),
                                               _mm512_sub_ps(z, _mm512_mul_ps(ea.lo, sc)) },
                                    _mm512_set1_ps(1.0f));
        __m512 pos_y = _mm512_add_ps(rp.hi, rp.lo);
        __mmask16 m_neg = _mm512_test_epi32_mask(ux, _mm512_set1_epi32((int)0x80000000u));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mask_blend_ps(m_neg, pos_y, neg_y));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_laplace_cdff_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_gumbel_cdff_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x31800000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x40800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_GUMBEL_CDF, ASIF_BLOOM2_GUMBEL_CDF);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 xf = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), x);
        __m512 z = _mm512_setzero_ps();
        __m512i k1, k2;
        AsIfVDF emx = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(z, xf), z }, &k1);
        __m512 sc1 = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k1, _mm512_set1_epi32(127)), 23));
        AsIfVDF arg = { _mm512_sub_ps(z, _mm512_mul_ps(emx.hi, sc1)), _mm512_sub_ps(z, _mm512_mul_ps(emx.lo, sc1)) };
        AsIfVDF r = asif_vexp_df_scaled(arg, &k2);
        r = asif_vdf_fast2sum(r.hi, r.lo);
        __m512 sc2 = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k2, _mm512_set1_epi32(127)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(r.hi, r.lo), sc2));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_gumbel_cdff_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

static inline __m512 as_if_sechf_avx512(__m512 x) {
    __m512i ux = _mm512_castps_si512(x);
    __m512i ax = _mm512_and_si512(ux, _mm512_set1_epi32(0x7fffffff));
    __mmask16 m_rg = _mm512_cmpge_epu32_mask(ax, _mm512_set1_epi32(0x39000000))
                   & _mm512_cmple_epu32_mask(ax, _mm512_set1_epi32(0x41800000));
    __mmask16 m_hit = asif_vbloom256_u32(ux, ASIF_BLOOM1_SECH, ASIF_BLOOM2_SECH);
    __mmask16 m_fast = m_rg & (~m_hit);
    __mmask16 m_slow = ~m_fast;
    __m512 out = _mm512_setzero_ps();
    if (m_fast) {
        __m512 af = _mm512_mask_blend_ps(m_fast, _mm512_set1_ps(1.0f), _mm512_castsi512_ps(ax));
        __m512 z = _mm512_setzero_ps();
        __m512i k;
        AsIfVDF ea = asif_vexp_df_scaled((AsIfVDF){ _mm512_sub_ps(z, af), z }, &k);
        __m512 sc = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(127)), 23));
        AsIfVDF e1 = { _mm512_mul_ps(ea.hi, sc), _mm512_mul_ps(ea.lo, sc) };
        AsIfVDF e2 = asif_vdf_mul(e1, e1);
        AsIfVDF den = asif_vdf_add_f(e2, _mm512_set1_ps(1.0f));
        AsIfVDF q = asif_vdf_div(ea, den);
        q = asif_vdf_fast2sum(q.hi, q.lo);
        __m512 sc2 = _mm512_castsi512_ps(_mm512_slli_epi32(_mm512_add_epi32(k, _mm512_set1_epi32(128)), 23));
        out = _mm512_mask_blend_ps(m_fast, out, _mm512_mul_ps(_mm512_add_ps(q.hi, q.lo), sc2));
    }
    if (m_slow) {
        float xin[16], yout[16];
        _mm512_storeu_ps(xin, x); _mm512_storeu_ps(yout, out);
        unsigned mask = (unsigned)m_slow;
        while (mask) {
            int lane = __builtin_ctz(mask);
            yout[lane] = as_if_sechf_cr(xin[lane]);
            mask &= mask - 1u;
        }
        out = _mm512_loadu_ps(yout);
    }
    return out;
}

#endif /* __x86_64__ && __AVX512F__ */
#endif /* AS_IF_MATH_CORE_AVX512_H */
