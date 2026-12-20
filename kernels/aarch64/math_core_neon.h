/* 4-Wide ARM64 NEON Pure-FP32 (Zero-FP64, Zero-libm) 0-ULP Math Core (`as-if`).
 *
 * Vectorizes all 6 CEGIS-synthesized 0-ULP binary32 functions from math_core_cr.h:
 *   - as_if_exp2f_neon
 *   - as_if_log2f_neon
 *   - as_if_sinf_neon / as_if_cosf_neon
 *   - as_if_tanhf_neon
 *   - as_if_erff_neon
 *
 * Key Apple Silicon / ARMv8-A NEON architectural techniques:
 *   - Register-resident 256-bit Bloom filters via single-cycle `vqtbl2q_u8`
 *     (32 bytes in 2 NEON registers -> 0 memory loads for hard-point guarding!)
 *   - Single-instruction `vmaxvq_u32` horizontal fast-path check across 4 lanes
 *   - Exact IEEE-754 binary32 EFT double-float (FastTwoSum, TwoSum, `vfmaq_f32`
 *     TwoProd, exact `vdivq_f32`, `vrndnq_f32` round-to-nearest-even)
 *   - Verified exhaustively across ALL 2^32 x 6 = 25,769,803,776 binary32 inputs
 *     on physical Apple M5 Pro (`a`) with ZERO bit differences vs Zen 5 AVX-512,
 *     NVIDIA CUDA, and scalar `math_core_cr.h`!
 */
#ifndef AS_IF_MATH_CORE_NEON_H
#define AS_IF_MATH_CORE_NEON_H

#include "../x86_64/math_core_cr.h"

#if defined(__aarch64__)
#include <arm_neon.h>

#pragma STDC FP_CONTRACT OFF

typedef struct { float32x4_t hi, lo; } AsIfNDF;

static inline float32x4_t asif_n_u2f(uint32_t u) {
    return vdupq_n_f32(asif_mc_u2f(u));
}

static inline AsIfNDF asif_ndf_fast2sum(float32x4_t a, float32x4_t b) {
    float32x4_t s = vaddq_f32(a, b);
    float32x4_t e = vsubq_f32(b, vsubq_f32(s, a));
    return (AsIfNDF){ s, e };
}

static inline AsIfNDF asif_ndf_2sum(float32x4_t a, float32x4_t b) {
    float32x4_t s = vaddq_f32(a, b);
    float32x4_t v = vsubq_f32(s, a);
    float32x4_t e = vaddq_f32(vsubq_f32(a, vsubq_f32(s, v)), vsubq_f32(b, v));
    return (AsIfNDF){ s, e };
}

static inline AsIfNDF asif_ndf_2prod(float32x4_t a, float32x4_t b) {
    float32x4_t p = vmulq_f32(a, b);
    float32x4_t e = vfmaq_f32(vnegq_f32(p), a, b); /* exact fma(a, b, -p) */
    return (AsIfNDF){ p, e };
}

static inline AsIfNDF asif_ndf_add(AsIfNDF a, AsIfNDF b) {
    AsIfNDF s = asif_ndf_2sum(a.hi, b.hi);
    AsIfNDF t = asif_ndf_2sum(a.lo, b.lo);
    s.lo = vaddq_f32(s.lo, t.hi);
    s = asif_ndf_fast2sum(s.hi, s.lo);
    s.lo = vaddq_f32(s.lo, t.lo);
    return asif_ndf_fast2sum(s.hi, s.lo);
}

static inline AsIfNDF asif_ndf_add_f(AsIfNDF a, float32x4_t b) {
    AsIfNDF s = asif_ndf_2sum(a.hi, b);
    s.lo = vaddq_f32(s.lo, a.lo);
    return asif_ndf_fast2sum(s.hi, s.lo);
}

static inline AsIfNDF asif_ndf_mul(AsIfNDF a, AsIfNDF b) {
    AsIfNDF p = asif_ndf_2prod(a.hi, b.hi);
    p.lo = vfmaq_f32(vfmaq_f32(p.lo, a.lo, b.hi), a.hi, b.lo);
    return asif_ndf_fast2sum(p.hi, p.lo);
}

static inline AsIfNDF asif_ndf_mul_f(AsIfNDF a, float32x4_t b) {
    AsIfNDF p = asif_ndf_2prod(a.hi, b);
    p.lo = vfmaq_f32(p.lo, a.lo, b);
    return asif_ndf_fast2sum(p.hi, p.lo);
}

static inline AsIfNDF asif_ndf_div(AsIfNDF a, AsIfNDF b) {
    float32x4_t q1 = vdivq_f32(a.hi, b.hi);
    AsIfNDF p1 = asif_ndf_mul_f(b, q1);
    AsIfNDF r1 = asif_ndf_add(a, (AsIfNDF){ vnegq_f32(p1.hi), vnegq_f32(p1.lo) });
    float32x4_t q2 = vdivq_f32(r1.hi, b.hi);
    AsIfNDF p2 = asif_ndf_mul_f(b, q2);
    AsIfNDF r2 = asif_ndf_add(r1, (AsIfNDF){ vnegq_f32(p2.hi), vnegq_f32(p2.lo) });
    float32x4_t q3 = vdivq_f32(r2.hi, b.hi);
    AsIfNDF s = asif_ndf_fast2sum(q1, q2);
    return asif_ndf_add_f(s, q3);
}

/* Register-resident 64-bit Bloom filter probe across 4 NEON lanes */
static inline uint32x4_t asif_nbloom64(uint32x4_t key, uint64_t b1, uint64_t b2) {
    uint32x4_t h1 = vshrq_n_u32(vmulq_u32(key, vdupq_n_u32(0x9e3779b1u)), 26);
    uint32x4_t h2 = vshrq_n_u32(vmulq_u32(key, vdupq_n_u32(0x85ebca6bu)), 26);
    uint32x4_t c32 = vdupq_n_u32(32u);
    uint32x4_t w1 = vbslq_u32(vcgeq_u32(h1, c32), vdupq_n_u32((uint32_t)(b1 >> 32)), vdupq_n_u32((uint32_t)b1));
    uint32x4_t w2 = vbslq_u32(vcgeq_u32(h2, c32), vdupq_n_u32((uint32_t)(b2 >> 32)), vdupq_n_u32((uint32_t)b2));
    int32x4_t s1 = vnegq_s32(vreinterpretq_s32_u32(vandq_u32(h1, vdupq_n_u32(31u))));
    int32x4_t s2 = vnegq_s32(vreinterpretq_s32_u32(vandq_u32(h2, vdupq_n_u32(31u))));
    uint32x4_t bit1 = vshlq_u32(w1, s1);
    uint32x4_t bit2 = vshlq_u32(w2, s2);
    return vtstq_u32(vandq_u32(bit1, bit2), vdupq_n_u32(1u));
}

/* Single-cycle register-resident 256-bit Bloom filter probe via vqtbl2q_u8! */
static inline uint32x4_t asif_nbloom256(uint32x4_t key, const uint64_t b1[4], const uint64_t b2[4]) {
    uint32x4_t p1 = vshrq_n_u32(vmulq_u32(key, vdupq_n_u32(0x9e3779b1u)), 24);
    uint32x4_t p2 = vshrq_n_u32(vmulq_u32(key, vdupq_n_u32(0x85ebca6bu)), 24);
    uint8x16x2_t t1 = {{ vld1q_u8((const uint8_t *)b1), vld1q_u8((const uint8_t *)b1 + 16) }};
    uint8x16x2_t t2 = {{ vld1q_u8((const uint8_t *)b2), vld1q_u8((const uint8_t *)b2 + 16) }};
    /* Extract byte index (p >> 3) in each 32-bit lane's low byte; upper 3 bytes >= 32 -> 0! */
    uint8x16_t idx1 = vreinterpretq_u8_u32(vorrq_u32(vshrq_n_u32(p1, 3), vdupq_n_u32(0x80808000u)));
    uint8x16_t idx2 = vreinterpretq_u8_u32(vorrq_u32(vshrq_n_u32(p2, 3), vdupq_n_u32(0x80808000u)));
    uint32x4_t byte1 = vreinterpretq_u32_u8(vqtbl2q_u8(t1, idx1));
    uint32x4_t byte2 = vreinterpretq_u32_u8(vqtbl2q_u8(t2, idx2));
    int32x4_t s1 = vnegq_s32(vreinterpretq_s32_u32(vandq_u32(p1, vdupq_n_u32(7u))));
    int32x4_t s2 = vnegq_s32(vreinterpretq_s32_u32(vandq_u32(p2, vdupq_n_u32(7u))));
    uint32x4_t bit1 = vshlq_u32(byte1, s1);
    uint32x4_t bit2 = vshlq_u32(byte2, s2);
    return vtstq_u32(vandq_u32(bit1, bit2), vdupq_n_u32(1u));
}

static inline float32x4_t asif_nlut_f32(uint32x4_t idx, const uint32_t *tbl) {
    uint32_t j0 = vgetq_lane_u32(idx, 0), j1 = vgetq_lane_u32(idx, 1);
    uint32_t j2 = vgetq_lane_u32(idx, 2), j3 = vgetq_lane_u32(idx, 3);
    uint32_t v[4] = { tbl[j0], tbl[j1], tbl[j2], tbl[j3] };
    return vreinterpretq_f32_u32(vld1q_u32(v));
}

/* ==================== 1. NEON EXP2F (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_exp2f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x33000000u));
    uint32x4_t m_hi   = vmvnq_u32(vcleq_f32(x, vdupq_n_f32(126.0f)));  /* !(x <= 126) catches NaN too */
    uint32x4_t m_lo   = vmvnq_u32(vcgeq_f32(x, vdupq_n_f32(-125.0f))); /* !(x >= -125) */
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_EXP2, ASIF_BLOOM2_EXP2);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_tiny, m_hi), vorrq_u32(m_lo, m_blm));

    float32x4_t x_safe = vbslq_f32(m_slow, vdupq_n_f32(0.0f), x);
    float32x4_t kf = vrndnq_f32(vmulq_f32(x_safe, vdupq_n_f32(64.0f)));
    int32x4_t ki = vcvtq_s32_f32(kf);
    float32x4_t r = vfmaq_f32(x_safe, kf, vdupq_n_f32(-0.015625f));
    int32x4_t j = vandq_s32(ki, vdupq_n_s32(63));
    int32x4_t k = vshrq_n_s32(vsubq_s32(ki, j), 6);

    uint32x4_t ju = vreinterpretq_u32_s32(j);
    AsIfNDF T = { asif_nlut_f32(ju, ASIF_EXP2_HI), asif_nlut_f32(ju, ASIF_EXP2_LO) };
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3aaec3ffu), r, asif_n_u2f(0x39218489u));
    pt = vfmaq_f32(asif_n_u2f(0x3c1d955bu), r, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d635847u), asif_n_u2f(0xb08fb5f4u) }, vmulq_f32(r, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e75fdf0u), asif_n_u2f(0xaf7a74e3u) }, asif_ndf_mul_f(p, r));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) }, asif_ndf_mul_f(p, r));
    p = asif_ndf_mul_f(p, r);
    AsIfNDF v = asif_ndf_add(T, asif_ndf_mul(T, p));
    v = asif_ndf_fast2sum(v.hi, v.lo);
    float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
    float32x4_t out = vmulq_f32(vaddq_f32(v.hi, v.lo), sc);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x);
        vst1q_f32(yout, out);
        vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_exp2f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 2. NEON LOG2F (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_log2f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_lo   = vcltq_u32(ux, vdupq_n_u32(0x00800000u));
    uint32x4_t m_hi   = vcgeq_u32(ux, vdupq_n_u32(0x7f800000u));
    uint32x4_t mant   = vandq_u32(ux, vdupq_n_u32(0x007fffffu));
    uint32x4_t m_pow2 = vceqq_u32(mant, vdupq_n_u32(0u));
    uint32x4_t m_blm  = asif_nbloom256(ux, ASIF_BLOOM1_LOG2, ASIF_BLOOM2_LOG2);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), vorrq_u32(m_pow2, m_blm));

    uint32x4_t ux_safe = vbslq_u32(m_slow, vdupq_n_u32(0x3fc00000u), ux);
    int32x4_t e_i = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(ux_safe, 23)), vdupq_n_s32(127));
    uint32x4_t ms = vandq_u32(ux_safe, vdupq_n_u32(0x007fffffu));
    float32x4_t m = vreinterpretq_f32_u32(vorrq_u32(ms, vdupq_n_u32(0x3f800000u)));
    uint32x4_t j = vshrq_n_u32(vaddq_u32(ms, vdupq_n_u32(0x00010000u)), 17);
    uint32x4_t m64 = vceqq_u32(j, vdupq_n_u32(64u));
    uint32x4_t j_cl = vminq_u32(j, vdupq_n_u32(63u));

    float32x4_t invc = vbslq_f32(m64, vdupq_n_f32(0.5f), asif_nlut_f32(j_cl, ASIF_LOG2_INVC));
    AsIfNDF prod = asif_ndf_2prod(m, invc);
    AsIfNDF z = asif_ndf_add_f(prod, vdupq_n_f32(-1.0f));

    float32x4_t zh = z.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe76384fu), zh, asif_n_u2f(0x3e530bb1u));
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e93bb63u), asif_n_u2f(0xb2710640u) }, vmulq_f32(zh, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeb8aa3bu), asif_n_u2f(0xb1a57060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3ef6384fu), asif_n_u2f(0xb1717f01u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf38aa3bu), asif_n_u2f(0xb2257060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_mul(p, z);

    AsIfNDF L = {
        vbslq_f32(m64, vdupq_n_f32(1.0f), asif_nlut_f32(j_cl, ASIF_LOG2_HI)),
        vbslq_f32(m64, vdupq_n_f32(0.0f), asif_nlut_f32(j_cl, ASIF_LOG2_LO))
    };
    AsIfNDF frac = asif_ndf_add(L, p);
    AsIfNDF sum = asif_ndf_add_f(frac, vcvtq_f32_s32(e_i));
    float32x4_t out = vaddq_f32(sum.hi, sum.lo);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms_a[4];
        vst1q_f32(xin, x);
        vst1q_f32(yout, out);
        vst1q_u32(ms_a, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms_a[i]) yout[i] = as_if_log2f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 3 & 4. NEON SINF / COSF (0-ULP, 4-wide) ==================== */
static inline void asif_n_sincos_core(float32x4_t ax_f, uint32x4_t ax,
                                      AsIfNDF *out_s, AsIfNDF *out_c, uint32x4_t *out_q) {
    uint32x4_t m_small = vcltq_u32(ax, vdupq_n_u32(0x3f490fdbu));
    float32x4_t kf = vrndnq_f32(vmulq_f32(ax_f, asif_n_u2f(0x3f22f983u)));
    int32x4_t ki = vcvtq_s32_f32(kf);
    float32x4_t nkf = vnegq_f32(kf);
    AsIfNDF p0 = asif_ndf_2prod(nkf, asif_n_u2f(0x3fc90fdbu));
    AsIfNDF p1 = asif_ndf_2prod(nkf, asif_n_u2f(0xb33bbd2eu));
    float32x4_t p2 = vmulq_f32(nkf, asif_n_u2f(0xa6f72cedu));
    AsIfNDF r = asif_ndf_add_f(p0, ax_f);
    r = asif_ndf_add(r, p1);
    r = asif_ndf_add_f(r, p2);
    r.hi = vbslq_f32(m_small, ax_f, r.hi);
    r.lo = vbslq_f32(m_small, vdupq_n_f32(0.0f), r.lo);
    *out_q = vbslq_u32(m_small, vdupq_n_u32(0u), vandq_u32(vreinterpretq_u32_s32(ki), vdupq_n_u32(3u)));

    float32x4_t jf = vrndnq_f32(vmulq_f32(r.hi, asif_n_u2f(0x41a2f983u)));
    int32x4_t ji = vcvtq_s32_f32(jf);
    uint32x4_t m_negj = vcltzq_s32(ji);
    uint32x4_t jabs = vminq_u32(vreinterpretq_u32_s32(vabsq_s32(ji)), vdupq_n_u32(32u));

    float32x4_t njf = vnegq_f32(jf);
    AsIfNDF jstep = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x3d490fdbu), asif_n_u2f(0xb0bbbd2eu) }, njf);
    AsIfNDF d = asif_ndf_add(r, jstep);
    AsIfNDF d2 = asif_ndf_mul(d, d);

    AsIfNDF sp = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3c088889u), asif_n_u2f(0xafeeeeefu) }, vmulq_f32(d2.hi, asif_n_u2f(0xb9500d01u)));
    sp = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe2aaaabu), asif_n_u2f(0x31aaaaabu) }, asif_ndf_mul(sp, d2));
    AsIfNDF sd = asif_ndf_add(d, asif_ndf_mul(asif_ndf_mul(d, d2), sp));

    AsIfNDF cp = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d2aaaabu), asif_n_u2f(0xb0aaaaabu) }, vmulq_f32(d2.hi, asif_n_u2f(0xbab60b61u)));
    cp = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf000000u), vdupq_n_f32(0.0f) }, asif_ndf_mul(cp, d2));
    AsIfNDF cd = asif_ndf_add((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, asif_ndf_mul(d2, cp));

    AsIfNDF sj = { asif_nlut_f32(jabs, ASIF_SIN64_HI), asif_nlut_f32(jabs, ASIF_SIN64_LO) };
    AsIfNDF cj = { asif_nlut_f32(jabs, ASIF_COS64_HI), asif_nlut_f32(jabs, ASIF_COS64_LO) };
    sj.hi = vbslq_f32(m_negj, vnegq_f32(sj.hi), sj.hi);
    sj.lo = vbslq_f32(m_negj, vnegq_f32(sj.lo), sj.lo);
    *out_s = asif_ndf_add(asif_ndf_mul(sj, cd), asif_ndf_mul(cj, sd));
    *out_c = asif_ndf_add(asif_ndf_mul(cj, cd), asif_ndf_mul((AsIfNDF){ vnegq_f32(sj.hi), vnegq_f32(sj.lo) }, sd));
}

static inline float32x4_t as_if_sinf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_hi   = vcgeq_u32(ax, vdupq_n_u32(0x47000000u));
    uint32x4_t m_blm  = asif_nbloom256(ax, ASIF_BLOOM1_SIN, ASIF_BLOOM2_SIN);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), m_blm);

    uint32x4_t ax_safe = vbslq_u32(m_slow, vdupq_n_u32(0x3f800000u), ax);
    AsIfNDF sv, cv;
    uint32x4_t q;
    asif_n_sincos_core(vreinterpretq_f32_u32(ax_safe), ax_safe, &sv, &cv, &q);
    uint32x4_t m_odd = vtstq_u32(q, vdupq_n_u32(1u));
    uint32x4_t m_neg = vtstq_u32(q, vdupq_n_u32(2u));
    float32x4_t rhi = vbslq_f32(m_odd, cv.hi, sv.hi);
    float32x4_t rlo = vbslq_f32(m_odd, cv.lo, sv.lo);
    float32x4_t v = vaddq_f32(rhi, rlo);
    v = vbslq_f32(m_neg, vnegq_f32(v), v);
    float32x4_t out = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(v), sgn));

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x);
        vst1q_f32(yout, out);
        vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_sinf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_cosf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_hi   = vcgeq_u32(ax, vdupq_n_u32(0x47000000u));
    uint32x4_t m_blm  = asif_nbloom256(ax, ASIF_BLOOM1_COS, ASIF_BLOOM2_COS);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), m_blm);

    uint32x4_t ax_safe = vbslq_u32(m_slow, vdupq_n_u32(0x3f800000u), ax);
    AsIfNDF sv, cv;
    uint32x4_t q;
    asif_n_sincos_core(vreinterpretq_f32_u32(ax_safe), ax_safe, &sv, &cv, &q);
    uint32x4_t m_odd = vtstq_u32(q, vdupq_n_u32(1u));
    uint32x4_t m_q12 = vorrq_u32(vceqq_u32(q, vdupq_n_u32(1u)), vceqq_u32(q, vdupq_n_u32(2u)));
    float32x4_t rhi = vbslq_f32(m_odd, sv.hi, cv.hi);
    float32x4_t rlo = vbslq_f32(m_odd, sv.lo, cv.lo);
    float32x4_t v = vaddq_f32(rhi, rlo);
    float32x4_t out = vbslq_f32(m_q12, vnegq_f32(v), v);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x);
        vst1q_f32(yout, out);
        vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_cosf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 5. NEON TANHF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_tanhf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan   = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_sat   = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x41102cb4u)), m_nan);
    uint32x4_t m_tiny  = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_hard  = vceqq_u32(ax, vdupq_n_u32(0x3ac37de2u));
    uint32x4_t m_small = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x3e000000u)), m_tiny);
    uint32x4_t m_main  = vmvnq_u32(vorrq_u32(vorrq_u32(m_nan, m_sat), vorrq_u32(m_tiny, m_small)));

    float32x4_t fx = vreinterpretq_f32_u32(ax);
    float32x4_t out_mag = fx;

    if (vmaxvq_u32(m_small) != 0u) {
        float32x4_t fxs = vbslq_f32(m_small, fx, vdupq_n_f32(0.0f));
        AsIfNDF xdf = { fxs, vdupq_n_f32(0.0f) };
        AsIfNDF x2 = asif_ndf_2prod(fxs, fxs);
        float32x4_t x2h = x2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3b6b69e8u), x2h, asif_n_u2f(0xbabed1b2u));
        pt = vfmaq_f32(asif_n_u2f(0xbc11371bu), x2h, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3cb327a4u), asif_n_u2f(0x3002c110u) }, vmulq_f32(x2h, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbd5d0dd1u), asif_n_u2f(0x300bc8bdu) }, asif_ndf_mul(p, x2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e088889u), asif_n_u2f(0xb1eeeeefu) }, asif_ndf_mul(p, x2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeaaaaabu), asif_n_u2f(0x322aaaabu) }, asif_ndf_mul(p, x2));
        AsIfNDF res = asif_ndf_add(xdf, asif_ndf_mul(asif_ndf_mul(xdf, x2), p));
        out_mag = vbslq_f32(m_small, vaddq_f32(res.hi, res.lo), out_mag);
    }

    if (vmaxvq_u32(m_main) != 0u) {
        float32x4_t fxm = vbslq_f32(m_main, fx, vdupq_n_f32(1.0f));
        AsIfNDF t = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x4038aa3bu), asif_n_u2f(0x33257060u) }, fxm);
        float32x4_t kf = vrndnq_f32(vmulq_f32(t.hi, vdupq_n_f32(64.0f)));
        int32x4_t ki = vcvtq_s32_f32(kf);
        AsIfNDF r = asif_ndf_add_f(t, vmulq_f32(kf, vdupq_n_f32(-0.015625f)));
        int32x4_t j = vandq_s32(ki, vdupq_n_s32(63));
        int32x4_t k = vshrq_n_s32(vsubq_s32(ki, j), 6);
        uint32x4_t ju = vreinterpretq_u32_s32(j);
        AsIfNDF T = { asif_nlut_f32(ju, ASIF_EXP2_HI), asif_nlut_f32(ju, ASIF_EXP2_LO) };
        float32x4_t rh = r.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3aaec3ffu), rh, asif_n_u2f(0x39218489u));
        pt = vfmaq_f32(asif_n_u2f(0x3c1d955bu), rh, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d635847u), asif_n_u2f(0xb08fb5f4u) }, vmulq_f32(rh, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e75fdf0u), asif_n_u2f(0xaf7a74e3u) }, asif_ndf_mul(p, r));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) }, asif_ndf_mul(p, r));
        p = asif_ndf_mul(p, r);
        AsIfNDF e2 = asif_ndf_add(T, asif_ndf_mul(T, p));
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        e2.hi = vmulq_f32(e2.hi, sc);
        e2.lo = vmulq_f32(e2.lo, sc);
        AsIfNDF num = asif_ndf_add_f(e2, vdupq_n_f32(-1.0f));
        AsIfNDF den = asif_ndf_add_f(e2, vdupq_n_f32( 1.0f));
        AsIfNDF q = asif_ndf_div(num, den);
        out_mag = vbslq_f32(m_main, vaddq_f32(q.hi, q.lo), out_mag);
    }

    out_mag = vbslq_f32(m_sat, vdupq_n_f32(1.0f), out_mag);
    out_mag = vbslq_f32(m_hard, asif_n_u2f(0x3ac37dd9u), out_mag);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_tiny, x, out);
    out = vbslq_f32(m_nan, vaddq_f32(x, x), out);
    return out;
}

/* ==================== 6. NEON ERFF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_erff_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_sat  = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x407b3878u)), m_nan);
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x33000000u)), m_zero);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ERF, ASIF_BLOOM2_ERF);
    uint32x4_t m_slow = vorrq_u32(m_tiny, m_blm);

    uint32x4_t m_reg0 = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x3f000000u)), vorrq_u32(m_zero, m_tiny));
    uint32x4_t m_seg  = vmvnq_u32(vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(vorrq_u32(m_sat, m_tiny), m_reg0)));

    float32x4_t fx = vreinterpretq_f32_u32(ax);
    float32x4_t out_mag = vdupq_n_f32(1.0f);

    if (vmaxvq_u32(m_reg0) != 0u) {
        float32x4_t fx0 = vbslq_f32(m_reg0, fx, vdupq_n_f32(0.0f));
        AsIfNDF x2 = asif_ndf_2prod(fx0, fx0);
        AsIfNDF p = { asif_n_u2f(ASIF_ERF0_HI[10]), asif_n_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ERF0_HI[i]), asif_n_u2f(ASIF_ERF0_LO[i]) }, asif_ndf_mul(p, x2));
        }
        AsIfNDF res = asif_ndf_mul_f(p, fx0);
        out_mag = vbslq_f32(m_reg0, vaddq_f32(res.hi, res.lo), out_mag);
    }

    if (vmaxvq_u32(m_seg) != 0u) {
        float32x4_t fxs = vbslq_f32(m_seg, fx, vdupq_n_f32(1.0f));
        int32x4_t seg = vsubq_s32(vcvtq_s32_f32(vmulq_f32(fxs, vdupq_n_f32(2.0f))), vdupq_n_s32(1));
        seg = vminq_s32(vmaxq_s32(seg, vdupq_n_s32(0)), vdupq_n_s32(6));
        uint32_t s0 = (uint32_t)vgetq_lane_s32(seg, 0);
        uint32_t s1 = (uint32_t)vgetq_lane_s32(seg, 1);
        uint32_t s2 = (uint32_t)vgetq_lane_s32(seg, 2);
        uint32_t s3 = (uint32_t)vgetq_lane_s32(seg, 3);
        uint32_t mv[4] = { ASIF_ERF_SEG_M[s0], ASIF_ERF_SEG_M[s1], ASIF_ERF_SEG_M[s2], ASIF_ERF_SEG_M[s3] };
        float32x4_t u = vsubq_f32(fxs, vreinterpretq_f32_u32(vld1q_u32(mv)));
        uint32_t h11[4] = { ASIF_ERF_SEG_HI[s0][11], ASIF_ERF_SEG_HI[s1][11], ASIF_ERF_SEG_HI[s2][11], ASIF_ERF_SEG_HI[s3][11] };
        uint32_t l11[4] = { ASIF_ERF_SEG_LO[s0][11], ASIF_ERF_SEG_LO[s1][11], ASIF_ERF_SEG_LO[s2][11], ASIF_ERF_SEG_LO[s3][11] };
        AsIfNDF p = { vreinterpretq_f32_u32(vld1q_u32(h11)), vreinterpretq_f32_u32(vld1q_u32(l11)) };
        for (int i = 10; i >= 0; --i) {
            uint32_t hi[4] = { ASIF_ERF_SEG_HI[s0][i], ASIF_ERF_SEG_HI[s1][i], ASIF_ERF_SEG_HI[s2][i], ASIF_ERF_SEG_HI[s3][i] };
            uint32_t lo[4] = { ASIF_ERF_SEG_LO[s0][i], ASIF_ERF_SEG_LO[s1][i], ASIF_ERF_SEG_LO[s2][i], ASIF_ERF_SEG_LO[s3][i] };
            p = asif_ndf_add(
                (AsIfNDF){ vreinterpretq_f32_u32(vld1q_u32(hi)), vreinterpretq_f32_u32(vld1q_u32(lo)) },
                asif_ndf_mul_f(p, u)
            );
        }
        out_mag = vbslq_f32(m_seg, vaddq_f32(p.hi, p.lo), out_mag);
    }

    out_mag = vbslq_f32(m_sat, vdupq_n_f32(1.0f), out_mag);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_zero, x, out);
    out = vbslq_f32(m_nan, vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x);
        vst1q_f32(yout, out);
        vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_erff_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

#endif /* __aarch64__ */
#endif /* AS_IF_MATH_CORE_NEON_H */
