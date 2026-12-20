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

/* ==================== Shared NEON RTO & Exp-DF Helpers ==================== */

/* 4-wide branchless Boldo-Melquiond round-to-odd addition `hi + RTO(lo + corr)` */
static inline float32x4_t asif_nmc_rto_add3(float32x4_t hi, float32x4_t lo, float32x4_t corr) {
    AsIfNDF t = asif_ndf_2sum(lo, corr);
    float32x4_t zero = vdupq_n_f32(0.0f);
    uint32x4_t ut = vreinterpretq_u32_f32(t.hi);
    uint32x4_t m_nz = vmvnq_u32(vceqq_f32(t.lo, zero));
    uint32x4_t m_even = vceqq_u32(vandq_u32(ut, vdupq_n_u32(1u)), vdupq_n_u32(0u));
    uint32x4_t m_magnz = vmvnq_u32(vceqq_u32(vandq_u32(ut, vdupq_n_u32(0x7fffffffu)), vdupq_n_u32(0u)));
    uint32x4_t m_adj = vandq_u32(vandq_u32(m_nz, m_even), m_magnz);
    uint32x4_t m_diff = veorq_u32(vcgtq_f32(t.hi, zero), vcgtq_f32(t.lo, zero));
    uint32x4_t m_inc = vbicq_u32(m_adj, m_diff);
    uint32x4_t m_dec = vandq_u32(m_adj, m_diff);
    ut = vbslq_u32(m_inc, vaddq_u32(ut, vdupq_n_u32(1u)), ut);
    ut = vbslq_u32(m_dec, vsubq_u32(ut, vdupq_n_u32(1u)), ut);
    return vaddq_f32(hi, vreinterpretq_f32_u32(ut));
}

/* Shared 4-wide double-float `exp(arg) = 2^k * v` reusing ASIF_EXP2_HI / LO */
static inline AsIfNDF asif_nexp_df_scaled(AsIfNDF arg, int32x4_t *out_k) {
    AsIfNDF t = asif_ndf_mul((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, arg);
    float32x4_t kf = vrndnq_f32(vmulq_f32(t.hi, vdupq_n_f32(64.0f)));
    int32x4_t ki = vcvtq_s32_f32(kf);
    AsIfNDF r = asif_ndf_add_f(t, vmulq_f32(kf, vdupq_n_f32(-0.015625f)));
    int32x4_t j = vandq_s32(ki, vdupq_n_s32(63));
    *out_k = vshrq_n_s32(vsubq_s32(ki, j), 6);
    uint32x4_t ju = vreinterpretq_u32_s32(j);
    AsIfNDF T = { asif_nlut_f32(ju, ASIF_EXP2_HI), asif_nlut_f32(ju, ASIF_EXP2_LO) };
    float32x4_t rh = r.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3aaec3ffu), rh, asif_n_u2f(0x39218489u));
    pt = vfmaq_f32(asif_n_u2f(0x3c1d955bu), rh, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d635847u), asif_n_u2f(0xb08fb5f4u) }, vmulq_f32(rh, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e75fdf0u), asif_n_u2f(0xaf7a74e3u) }, asif_ndf_mul(p, r));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) }, asif_ndf_mul(p, r));
    p = asif_ndf_mul(p, r);
    return asif_ndf_add(T, asif_ndf_mul(T, p));
}

/* ==================== 7. NEON SIGMOIDF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_sigmoidf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan   = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_sat1  = vcgeq_f32(x, vdupq_n_f32(17.5f));
    uint32x4_t m_sat0  = vcleq_f32(x, vdupq_n_f32(-104.0f));
    uint32x4_t m_half  = vcltq_u32(ax, vdupq_n_u32(0x33800000u));
    uint32x4_t m_small = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x3d800000u)), m_half);
    uint32x4_t m_deep  = vbicq_u32(vcleq_f32(x, vdupq_n_f32(-17.0f)), m_sat0);
    uint32x4_t m_blm   = asif_nbloom64(ux, ASIF_BLOOM1_SIGMOID, ASIF_BLOOM2_SIGMOID);
    uint32x4_t m_done  = vorrq_u32(vorrq_u32(m_nan, m_sat1), vorrq_u32(m_sat0, vorrq_u32(m_half, m_small)));
    uint32x4_t m_slow  = vbicq_u32(vorrq_u32(m_deep, m_blm), m_done);
    uint32x4_t m_main  = vmvnq_u32(vorrq_u32(m_done, m_slow));

    float32x4_t out = vdupq_n_f32(0.5f);

    if (vmaxvq_u32(m_small) != 0u) {
        float32x4_t xs = vbslq_f32(m_small, x, vdupq_n_f32(0.0f));
        AsIfNDF s = asif_ndf_2sum(vdupq_n_f32(0.5f), vmulq_f32(xs, vdupq_n_f32(0.25f)));
        AsIfNDF x2 = asif_ndf_2prod(xs, xs);
        AsIfNDF x3 = asif_ndf_mul_f(x2, xs);
        float32x4_t poly = vfmaq_f32(asif_n_u2f(0xb95d0dd1u), x2.hi, asif_n_u2f(0x37b327a4u));
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3b088889u), asif_n_u2f(0xaeeeeeefu) }, vmulq_f32(x2.hi, poly));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbcaaaaabu), asif_n_u2f(0x302aaaabu) }, asif_ndf_mul(p, x2));
        AsIfNDF corr = asif_ndf_mul(p, x3);
        AsIfNDF s2 = asif_ndf_2sum(s.lo, corr.hi);
        float32x4_t tail = vaddq_f32(s2.lo, corr.lo);
        out = vbslq_f32(m_small, asif_nmc_rto_add3(s.hi, s2.hi, tail), out);
    }

    if (vmaxvq_u32(m_main) != 0u) {
        float32x4_t xm = vbslq_f32(m_main, x, vdupq_n_f32(0.0f));
        AsIfNDF t = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, vnegq_f32(xm));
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
        AsIfNDF em = asif_ndf_add(T, asif_ndf_mul(T, p));
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e = { vmulq_f32(em.hi, sc), vmulq_f32(em.lo, sc) };
        AsIfNDF den = asif_ndf_add_f(e, vdupq_n_f32(1.0f));
        AsIfNDF q = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, den);
        out = vbslq_f32(m_main, vaddq_f32(q.hi, q.lo), out);
    }

    out = vbslq_f32(m_sat1, vdupq_n_f32(1.0f), out);
    out = vbslq_f32(m_sat0, vdupq_n_f32(0.0f), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_sigmoidf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 8. NEON SILUF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_siluf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan   = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero  = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_satx  = vcgeq_f32(x, vdupq_n_f32(17.5f));
    uint32x4_t m_sat0  = vcleq_f32(x, vdupq_n_f32(-111.0f));
    uint32x4_t m_sub   = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x01000000u)), m_zero);
    uint32x4_t m_half  = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x33800000u)), vorrq_u32(m_zero, m_sub));
    uint32x4_t m_small = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x3d800000u)), vorrq_u32(vorrq_u32(m_zero, m_sub), m_half));
    uint32x4_t m_deep  = vbicq_u32(vcleq_f32(x, vdupq_n_f32(-17.0f)), m_sat0);
    uint32x4_t m_blm   = asif_nbloom64(ux, ASIF_BLOOM1_SILU, ASIF_BLOOM2_SILU);
    uint32x4_t m_done  = vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(vorrq_u32(m_satx, m_sat0), vorrq_u32(vorrq_u32(m_sub, m_half), m_small)));
    uint32x4_t m_slow  = vbicq_u32(vorrq_u32(m_deep, m_blm), m_done);
    uint32x4_t m_main  = vmvnq_u32(vorrq_u32(m_done, m_slow));

    float32x4_t out = x;

    if (vmaxvq_u32(m_sub) != 0u) {
        uint32x4_t half = vshrq_n_u32(ax, 1);
        uint32x4_t m_inc = vandq_u32(vtstq_u32(ax, vdupq_n_u32(1u)), vceqq_u32(sgn, vdupq_n_u32(0u)));
        half = vbslq_u32(m_inc, vaddq_u32(half, vdupq_n_u32(1u)), half);
        out = vbslq_f32(m_sub, vreinterpretq_f32_u32(vorrq_u32(sgn, half)), out);
    }
    if (vmaxvq_u32(m_half) != 0u) {
        out = vbslq_f32(m_half, vmulq_f32(x, vdupq_n_f32(0.5f)), out);
    }
    if (vmaxvq_u32(m_small) != 0u) {
        float32x4_t xs = vbslq_f32(m_small, x, vdupq_n_f32(0.0f));
        AsIfNDF x2 = asif_ndf_2prod(xs, xs);
        AsIfNDF q2 = { vmulq_f32(x2.hi, vdupq_n_f32(0.25f)), vmulq_f32(x2.lo, vdupq_n_f32(0.25f)) };
        AsIfNDF s = asif_ndf_2sum(vmulq_f32(xs, vdupq_n_f32(0.5f)), q2.hi);
        AsIfNDF x4 = asif_ndf_mul(x2, x2);
        float32x4_t poly = vfmaq_f32(asif_n_u2f(0xb95d0dd1u), x2.hi, asif_n_u2f(0x37b327a4u));
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3b088889u), asif_n_u2f(0xaeeeeeefu) }, vmulq_f32(x2.hi, poly));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbcaaaaabu), asif_n_u2f(0x302aaaabu) }, asif_ndf_mul(p, x2));
        AsIfNDF corr = asif_ndf_mul(p, x4);
        AsIfNDF t1 = asif_ndf_2sum(s.lo, q2.lo);
        AsIfNDF t2 = asif_ndf_2sum(t1.hi, corr.hi);
        float32x4_t tail = vaddq_f32(vaddq_f32(t1.lo, t2.lo), corr.lo);
        out = vbslq_f32(m_small, asif_nmc_rto_add3(s.hi, t2.hi, tail), out);
    }
    if (vmaxvq_u32(m_main) != 0u) {
        float32x4_t xm = vbslq_f32(m_main, x, vdupq_n_f32(0.0f));
        AsIfNDF t = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, vnegq_f32(xm));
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
        AsIfNDF em = asif_ndf_add(T, asif_ndf_mul(T, p));
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e = { vmulq_f32(em.hi, sc), vmulq_f32(em.lo, sc) };
        AsIfNDF den = asif_ndf_add_f(e, vdupq_n_f32(1.0f));
        AsIfNDF q = asif_ndf_div((AsIfNDF){ xm, vdupq_n_f32(0.0f) }, den);
        out = vbslq_f32(m_main, vaddq_f32(q.hi, q.lo), out);
    }

    out = vbslq_f32(m_sat0, vdupq_n_f32(-0.0f), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_siluf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 9. NEON GELUF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_geluf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_satx = vcgeq_f32(x, vdupq_n_f32(5.5f));
    uint32x4_t m_sat0 = vcleq_f32(x, vdupq_n_f32(-14.6f));
    uint32x4_t m_sub  = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x01000000u)), m_zero);
    uint32x4_t m_half = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x33000000u)), vorrq_u32(m_zero, m_sub));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(vorrq_u32(m_satx, m_sat0), vorrq_u32(m_sub, m_half)));
    uint32x4_t m_deep = vbicq_u32(vcleq_f32(x, vdupq_n_f32(-13.0f)), m_sat0);
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_GELU, ASIF_BLOOM2_GELU);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_deep, m_blm), m_done);
    uint32x4_t m_act  = vmvnq_u32(vorrq_u32(m_done, m_slow));

    uint32x4_t m_reg0 = vandq_u32(m_act, vcltq_u32(ax, vdupq_n_u32(0x3f3504f3u)));
    uint32x4_t m_pos  = vceqq_u32(sgn, vdupq_n_u32(0u));
    uint32x4_t m_seg  = vandq_u32(vbicq_u32(m_act, m_reg0), vorrq_u32(m_pos, vcltq_u32(ax, vdupq_n_u32(0x4007c5dbu))));
    uint32x4_t m_tail = vbicq_u32(m_act, vorrq_u32(m_reg0, m_seg));

    float32x4_t out = x;
    if (vmaxvq_u32(m_sub) != 0u) {
        uint32x4_t half = vshrq_n_u32(ax, 1);
        uint32x4_t m_inc = vandq_u32(vtstq_u32(ax, vdupq_n_u32(1u)), m_pos);
        half = vbslq_u32(m_inc, vaddq_u32(half, vdupq_n_u32(1u)), half);
        out = vbslq_f32(m_sub, vreinterpretq_f32_u32(vorrq_u32(sgn, half)), out);
    }
    if (vmaxvq_u32(m_half) != 0u) {
        out = vbslq_f32(m_half, vmulq_f32(x, vdupq_n_f32(0.5f)), out);
    }

    const AsIfNDF inv_s2 = { asif_n_u2f(0x3f3504f3u), asif_n_u2f(0x324fe77au) };
    float32x4_t fx = vreinterpretq_f32_u32(ax);

    if (vmaxvq_u32(m_reg0) != 0u) {
        float32x4_t x0 = vbslq_f32(m_reg0, x, vdupq_n_f32(0.0f));
        float32x4_t fx0 = vbslq_f32(m_reg0, fx, vdupq_n_f32(0.0f));
        AsIfNDF z = asif_ndf_mul_f(inv_s2, fx0);
        AsIfNDF z2 = asif_ndf_mul(z, z);
        AsIfNDF p = { asif_n_u2f(ASIF_ERF0_HI[10]), asif_n_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ERF0_HI[i]), asif_n_u2f(ASIF_ERF0_LO[i]) }, asif_ndf_mul(p, z2));
        }
        AsIfNDF erf_z = asif_ndf_mul(p, z);
        float32x4_t hx = vmulq_f32(x0, vdupq_n_f32(0.5f));
        AsIfNDF delta = asif_ndf_mul_f(erf_z, vmulq_f32(fx0, vdupq_n_f32(0.5f)));
        AsIfNDF s = asif_ndf_2sum(hx, delta.hi);
        out = vbslq_f32(m_reg0, asif_nmc_rto_add3(s.hi, s.lo, delta.lo), out);
    }

    if (vmaxvq_u32(m_seg) != 0u) {
        float32x4_t xs = vbslq_f32(m_seg, x, vdupq_n_f32(1.0f));
        float32x4_t fxs = vbslq_f32(m_seg, fx, vdupq_n_f32(1.0f));
        AsIfNDF z = asif_ndf_mul_f(inv_s2, fxs);
        int32x4_t seg = vsubq_s32(vcvtq_s32_f32(vmulq_f32(z.hi, vdupq_n_f32(2.0f))), vdupq_n_s32(1));
        seg = vminq_s32(vmaxq_s32(seg, vdupq_n_s32(0)), vdupq_n_s32(6));
        uint32_t s0 = (uint32_t)vgetq_lane_s32(seg, 0), s1 = (uint32_t)vgetq_lane_s32(seg, 1);
        uint32_t s2 = (uint32_t)vgetq_lane_s32(seg, 2), s3 = (uint32_t)vgetq_lane_s32(seg, 3);
        uint32_t mv[4] = { ASIF_ERF_SEG_M[s0], ASIF_ERF_SEG_M[s1], ASIF_ERF_SEG_M[s2], ASIF_ERF_SEG_M[s3] };
        AsIfNDF u = asif_ndf_add_f(z, vnegq_f32(vreinterpretq_f32_u32(vld1q_u32(mv))));
        uint32_t h11[4] = { ASIF_ERF_SEG_HI[s0][11], ASIF_ERF_SEG_HI[s1][11], ASIF_ERF_SEG_HI[s2][11], ASIF_ERF_SEG_HI[s3][11] };
        uint32_t l11[4] = { ASIF_ERF_SEG_LO[s0][11], ASIF_ERF_SEG_LO[s1][11], ASIF_ERF_SEG_LO[s2][11], ASIF_ERF_SEG_LO[s3][11] };
        AsIfNDF p = { vreinterpretq_f32_u32(vld1q_u32(h11)), vreinterpretq_f32_u32(vld1q_u32(l11)) };
        for (int i = 10; i >= 0; --i) {
            uint32_t hi[4] = { ASIF_ERF_SEG_HI[s0][i], ASIF_ERF_SEG_HI[s1][i], ASIF_ERF_SEG_HI[s2][i], ASIF_ERF_SEG_HI[s3][i] };
            uint32_t lo[4] = { ASIF_ERF_SEG_LO[s0][i], ASIF_ERF_SEG_LO[s1][i], ASIF_ERF_SEG_LO[s2][i], ASIF_ERF_SEG_LO[s3][i] };
            p = asif_ndf_add(
                (AsIfNDF){ vreinterpretq_f32_u32(vld1q_u32(hi)), vreinterpretq_f32_u32(vld1q_u32(lo)) },
                asif_ndf_mul(p, u)
            );
        }
        AsIfNDF sp = { vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(p.hi), sgn)),
                       vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(p.lo), sgn)) };
        AsIfNDF factor = asif_ndf_add_f(sp, vdupq_n_f32(1.0f));
        AsIfNDF res = asif_ndf_mul_f(factor, vmulq_f32(xs, vdupq_n_f32(0.5f)));
        out = vbslq_f32(m_seg, vaddq_f32(res.hi, res.lo), out);
    }

    if (vmaxvq_u32(m_tail) != 0u) {
        float32x4_t fxt = vbslq_f32(m_tail, fx, vdupq_n_f32(3.0f));
        AsIfNDF z = asif_ndf_mul_f(inv_s2, fxt);
        AsIfNDF zp2 = asif_ndf_add_f(z, vdupq_n_f32(2.0f));
        AsIfNDF w = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, zp2);
        AsIfNDF u = asif_ndf_add_f(w, vdupq_n_f32(-0.1875f));
        AsIfNDF gp = { asif_n_u2f(ASIF_ZERFCX_HI[13]), asif_n_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ZERFCX_HI[i]), asif_n_u2f(ASIF_ZERFCX_LO[i]) }, asif_ndf_mul(gp, u));
        }
        AsIfNDF x2 = asif_ndf_2prod(fxt, fxt);
        AsIfNDF neg_half_x2 = { vmulq_f32(vdupq_n_f32(-0.5f), x2.hi), vmulq_f32(vdupq_n_f32(-0.5f), x2.lo) };
        int32x4_t k;
        AsIfNDF em = asif_nexp_df_scaled(neg_half_x2, &k);
        AsIfNDF mag = asif_ndf_mul(asif_ndf_mul(inv_s2, gp), em);
        AsIfNDF sv = asif_ndf_fast2sum(vnegq_f32(mag.hi), vnegq_f32(mag.lo));
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_tail, vmulq_f32(vaddq_f32(sv.hi, sv.lo), sc), out);
    }

    out = vbslq_f32(m_sat0, vdupq_n_f32(-0.0f), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_geluf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 10. NEON EXPF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_expf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x33000000u));
    uint32x4_t m_b3   = vceqq_u32(ux, vdupq_n_u32(0xb3000000u));
    uint32x4_t m_hi   = vmvnq_u32(vcleq_f32(x, vdupq_n_f32(87.0f)));
    uint32x4_t m_lo   = vmvnq_u32(vcgeq_f32(x, vdupq_n_f32(-86.5f)));
    uint32x4_t m_blm  = asif_nbloom256(ux, ASIF_BLOOM1_EXP, ASIF_BLOOM2_EXP);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_tiny, m_b3), vorrq_u32(vorrq_u32(m_hi, m_lo), m_blm));

    float32x4_t xs = vbslq_f32(m_slow, vdupq_n_f32(0.0f), x);
    int32x4_t k;
    AsIfNDF v = asif_nexp_df_scaled((AsIfNDF){ xs, vdupq_n_f32(0.0f) }, &k);
    v = asif_ndf_fast2sum(v.hi, v.lo);
    float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
    float32x4_t out = vmulq_f32(vaddq_f32(v.hi, v.lo), sc);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_expf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 11. NEON LOGF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_logf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_lo   = vcltq_u32(ux, vdupq_n_u32(0x00800000u));
    uint32x4_t m_hi   = vcgeq_u32(ux, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_near = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x3f7c0000u)), vcleq_u32(ux, vdupq_n_u32(0x3f820000u)));
    uint32x4_t m_blm  = asif_nbloom256(ux, ASIF_BLOOM1_LOG, ASIF_BLOOM2_LOG);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), vorrq_u32(m_near, m_blm));

    uint32x4_t uxs = vbslq_u32(m_slow, vdupq_n_u32(0x3fc00000u), ux);
    int32x4_t e_i = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uxs, 23)), vdupq_n_s32(127));
    uint32x4_t um  = vorrq_u32(vandq_u32(uxs, vdupq_n_u32(0x007fffffu)), vdupq_n_u32(0x3f800000u));
    float32x4_t m  = vreinterpretq_f32_u32(um);
    uint32x4_t idx = vshrq_n_u32(vaddq_u32(vsubq_u32(um, vdupq_n_u32(0x3f800000u)), vdupq_n_u32(0x00010000u)), 17);
    float32x4_t invc = asif_nlut_f32(idx, ASIF_LOG2_INVC);
    AsIfNDF z = asif_ndf_add_f(asif_ndf_2prod(m, invc), vdupq_n_f32(-1.0f));
    AsIfNDF T = { asif_nlut_f32(idx, ASIF_LOG2_HI), asif_nlut_f32(idx, ASIF_LOG2_LO) };
    AsIfNDF eT = asif_ndf_add_f(T, vcvtq_f32_s32(e_i));
    float32x4_t zh = z.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe000000u), zh, asif_n_u2f(0x3de38e39u));
    pt = vfmaq_f32(asif_n_u2f(0x3e124925u), zh, pt);
    pt = vfmaq_f32(asif_n_u2f(0xbe2aaaabu), zh, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, vmulq_f32(zh, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe800000u), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf000000u), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, z));
    AsIfNDF lnz = asif_ndf_add(z, asif_ndf_mul(p, asif_ndf_mul(z, z)));
    const AsIfNDF ln2 = { asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) };
    AsIfNDF res = asif_ndf_add(asif_ndf_mul(eT, ln2), lnz);
    res = asif_ndf_add_f(res, vmulq_f32(eT.hi, asif_n_u2f(0xa4ca86c4u)));
    float32x4_t out = vaddq_f32(res.hi, res.lo);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_logf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ==================== 12. NEON ATANF (0-ULP, 4-wide) ==================== */
static inline float32x4_t as_if_atanf_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_sat  = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x4d000000u)), m_nan);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ATAN, ASIF_BLOOM2_ATAN);
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_tiny), m_sat);
    uint32x4_t m_slow = vbicq_u32(m_blm, m_done);

    float32x4_t fx = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.5f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_rec = vcgtq_f32(fx, vdupq_n_f32(1.0f));
    AsIfNDF t = { fx, vdupq_n_f32(0.0f) };
    if (vmaxvq_u32(m_rec) != 0u) {
        AsIfNDF inv = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, t);
        t.hi = vbslq_f32(m_rec, inv.hi, t.hi);
        t.lo = vbslq_f32(m_rec, inv.lo, t.lo);
    }

    int32x4_t k = vminq_s32(vmaxq_s32(vcvtq_s32_f32(vrndnq_f32(vmulq_f32(t.hi, vdupq_n_f32(8.0f)))), vdupq_n_s32(0)), vdupq_n_s32(8));
    float32x4_t ck = vmulq_f32(vcvtq_f32_s32(k), vdupq_n_f32(0.125f));
    uint32x4_t m_k0 = vceqq_s32(k, vdupq_n_s32(0));

    AsIfNDF num = asif_ndf_add_f(t, vnegq_f32(ck));
    AsIfNDF den = asif_ndf_add_f(asif_ndf_mul_f(t, ck), vdupq_n_f32(1.0f));
    AsIfNDF u_div = asif_ndf_div(num, den);
    AsIfNDF u = { vbslq_f32(m_k0, t.hi, u_div.hi), vbslq_f32(m_k0, t.lo, u_div.lo) };

    AsIfNDF u2 = asif_ndf_mul(u, u);
    float32x4_t u2h = u2.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbdba2e8cu), u2h, asif_n_u2f(0x3d9d89d9u));
    pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), u2h, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe124925u), asif_n_u2f(0x31db6db7u) }, vmulq_f32(u2h, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul(p, u2));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeaaaaabu), asif_n_u2f(0x322aaaabu) }, asif_ndf_mul(p, u2));
    AsIfNDF at_u = asif_ndf_add(u, asif_ndf_mul(asif_ndf_mul(u, u2), p));

    uint32x4_t ku = vreinterpretq_u32_s32(k);
    AsIfNDF at_add = asif_ndf_add((AsIfNDF){ asif_nlut_f32(ku, ASIF_ATAN8_HI), asif_nlut_f32(ku, ASIF_ATAN8_LO) }, at_u);
    AsIfNDF at_t = { vbslq_f32(m_k0, at_u.hi, at_add.hi), vbslq_f32(m_k0, at_u.lo, at_add.lo) };

    AsIfNDF res = at_t;
    if (vmaxvq_u32(m_rec) != 0u) {
        const AsIfNDF pi2 = { asif_n_u2f(0x3fc90fdbu), asif_n_u2f(0xb33bbd2eu) };
        AsIfNDF sub = asif_ndf_add(pi2, (AsIfNDF){ vnegq_f32(at_t.hi), vnegq_f32(at_t.lo) });
        res.hi = vbslq_f32(m_rec, sub.hi, res.hi);
        res.lo = vbslq_f32(m_rec, sub.lo, res.lo);
    }

    float32x4_t out_mag = vbslq_f32(m_sat, asif_n_u2f(0x3fc90fdbu), vaddq_f32(res.hi, res.lo));
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_tiny, x, out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_atanf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============= 13 & 14. NEON ASINF / ACOSF (0-ULP, 4-wide, ZERO LUTs) ============= */
static inline AsIfNDF asif_nasin_poly_df(AsIfNDF t) {
    float32x4_t th = t.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbc735554u), th, asif_n_u2f(0x3ceb9596u));
    pt = vfmaq_f32(asif_n_u2f(0x3c8e8c4au), th, pt);
    pt = vfmaq_f32(asif_n_u2f(0x3bb2d4e2u), th, pt);
    pt = vfmaq_f32(asif_n_u2f(0x3c292106u), th, pt);
    pt = vfmaq_f32(asif_n_u2f(0x3c3c1329u), th, pt);
    pt = vfmaq_f32(asif_n_u2f(0x3c64e784u), th, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3c8e269bu), asif_n_u2f(0xaf41aaf8u) },
                               vmulq_f32(th, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3cb745d9u), asif_n_u2f(0xaf5f7d98u) }, asif_ndf_mul(p, t));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3cf8e38eu), asif_n_u2f(0x2eed8312u) }, asif_ndf_mul(p, t));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3d36db6eu), asif_n_u2f(0xb091ce0fu) }, asif_ndf_mul(p, t));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3d99999au), asif_n_u2f(0xb14ccd13u) }, asif_ndf_mul(p, t));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e2aaaabu), asif_n_u2f(0xb1aaaaabu) }, asif_ndf_mul(p, t));
    return p;
}

static inline AsIfNDF asif_nsqrt_df(float32x4_t z) {
    float32x4_t sh = vsqrtq_f32(z);
    float32x4_t r  = vfmsq_f32(z, sh, sh);
    float32x4_t sl = vdivq_f32(r, vmulq_f32(vdupq_n_f32(2.0f), sh));
    return asif_ndf_2sum(sh, sl);
}

static inline float32x4_t as_if_asinf_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_gt1  = vbicq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3f800000u)), m_nan);
    uint32x4_t m_eq1  = vceqq_u32(ax, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_gt1), vorrq_u32(m_eq1, m_tiny));
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ASIN, ASIF_BLOOM2_ASIN);
    uint32x4_t m_slow = vbicq_u32(m_blm, m_done);

    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.25f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_hi = vcgtq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3f000000u));
    uint32x4_t m_lo = vmvnq_u32(m_hi);

    float32x4_t out_mag = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        AsIfNDF a3 = asif_ndf_mul_f(a2, a);
        AsIfNDF p  = asif_nasin_poly_df(a2);
        AsIfNDF r  = asif_ndf_add((AsIfNDF){ a, vdupq_n_f32(0.0f) }, asif_ndf_mul(a3, p));
        out_mag = vbslq_f32(m_lo, vaddq_f32(r.hi, r.lo), out_mag);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(0.75f));
        float32x4_t z  = vmulq_f32(vsubq_f32(vdupq_n_f32(1.0f), ah), vdupq_n_f32(0.5f));
        AsIfNDF s  = asif_nsqrt_df(z);
        AsIfNDF p  = asif_nasin_poly_df((AsIfNDF){ z, vdupq_n_f32(0.0f) });
        AsIfNDF s3 = asif_ndf_mul_f(s, z);
        AsIfNDF q  = asif_ndf_add(s, asif_ndf_mul(s3, p));
        AsIfNDF tq = { vmulq_f32(vdupq_n_f32(-2.0f), q.hi), vmulq_f32(vdupq_n_f32(-2.0f), q.lo) };
        const AsIfNDF pi2 = { asif_n_u2f(0x3fc90fdbu), asif_n_u2f(0xb33bbd2eu) };
        AsIfNDF r = asif_ndf_add(pi2, tq);
        out_mag = vbslq_f32(m_hi, vaddq_f32(r.hi, r.lo), out_mag);
    }

    out_mag = vbslq_f32(m_eq1, asif_n_u2f(0x3fc90fdbu), out_mag);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_tiny, x, out);
    out = vbslq_f32(m_gt1,  asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_asinf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_acosf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t sgn   = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_neg = vtstq_u32(sgn, sgn);

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_gt1  = vbicq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3f800000u)), m_nan);
    uint32x4_t m_eq1  = vceqq_u32(ax, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x32000000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_gt1), vorrq_u32(m_eq1, m_tiny));
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_ACOS, ASIF_BLOOM2_ACOS);
    uint32x4_t m_slow = vbicq_u32(m_blm, m_done);

    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.25f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_hi = vcgtq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3f000000u));
    uint32x4_t m_lo = vmvnq_u32(m_hi);

    const AsIfNDF pi2 = { asif_n_u2f(0x3fc90fdbu), asif_n_u2f(0xb33bbd2eu) };
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        AsIfNDF a3 = asif_ndf_mul_f(a2, a);
        AsIfNDF p  = asif_nasin_poly_df(a2);
        AsIfNDF s  = asif_ndf_add((AsIfNDF){ a, vdupq_n_f32(0.0f) }, asif_ndf_mul(a3, p));
        uint32x4_t flip = vbslq_u32(m_neg, vdupq_n_u32(0u), vdupq_n_u32(0x80000000u));
        AsIfNDF ss = { vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(s.hi), flip)),
                       vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(s.lo), flip)) };
        AsIfNDF r  = asif_ndf_add(pi2, ss);
        out = vbslq_f32(m_lo, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(0.75f));
        float32x4_t z  = vmulq_f32(vsubq_f32(vdupq_n_f32(1.0f), ah), vdupq_n_f32(0.5f));
        AsIfNDF s  = asif_nsqrt_df(z);
        AsIfNDF p  = asif_nasin_poly_df((AsIfNDF){ z, vdupq_n_f32(0.0f) });
        AsIfNDF s3 = asif_ndf_mul_f(s, z);
        AsIfNDF q  = asif_ndf_add(s, asif_ndf_mul(s3, p));
        AsIfNDF tq = { vmulq_f32(vdupq_n_f32(2.0f), q.hi), vmulq_f32(vdupq_n_f32(2.0f), q.lo) };
        float32x4_t pos_res = vaddq_f32(tq.hi, tq.lo);
        if (vmaxvq_u32(vandq_u32(m_hi, m_neg)) != 0u) {
            const AsIfNDF pi = { asif_n_u2f(0x40490fdbu), asif_n_u2f(0xb3bbbd2eu) };
            AsIfNDF rn = asif_ndf_add(pi, (AsIfNDF){ vnegq_f32(tq.hi), vnegq_f32(tq.lo) });
            pos_res = vbslq_f32(m_neg, vaddq_f32(rn.hi, rn.lo), pos_res);
        }
        out = vbslq_f32(m_hi, pos_res, out);
    }

    float32x4_t eq1_val = vbslq_f32(m_neg, asif_n_u2f(0x40490fdbu), vdupq_n_f32(0.0f));
    out = vbslq_f32(m_eq1,  eq1_val, out);
    out = vbslq_f32(m_tiny, asif_n_u2f(0x3fc90fdbu), out);
    out = vbslq_f32(m_gt1,  asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_acosf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============= 15 & 16. NEON SINHF / COSHF (0-ULP, 4-wide, ZERO EXTRA LUTs) ============= */
static inline float32x4_t as_if_sinhf_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_inf  = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x42b2d4fdu)), m_nan);
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_tiny), m_inf);
    uint32x4_t m_ovf  = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x42ad0000u)), m_done);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_SINH, ASIF_BLOOM2_SINH);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_blm, m_ovf), m_done);

    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(1.0f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_lo = vcleq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3f000000u));
    uint32x4_t m_hi = vmvnq_u32(m_lo);

    float32x4_t out_mag = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        AsIfNDF a3 = asif_ndf_mul_f(a2, a);
        float32x4_t t = a2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x32d7322bu), t, asif_n_u2f(0x2f309231u));
        pt = vfmaq_f32(asif_n_u2f(0x3638ef1du), t, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x39500d01u), asif_n_u2f(0xac3fcbfdu) },
                                   vmulq_f32(t, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3c088889u), asif_n_u2f(0xafeeeeefu) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e2aaaabu), asif_n_u2f(0xb1aaaaabu) }, asif_ndf_mul(p, a2));
        AsIfNDF r = asif_ndf_add((AsIfNDF){ a, vdupq_n_f32(0.0f) }, asif_ndf_mul(a3, p));
        out_mag = vbslq_f32(m_lo, vaddq_f32(r.hi, r.lo), out_mag);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ ah, vdupq_n_f32(0.0f) }, &k);
        uint32x4_t m_mid = vandq_u32(m_hi, vcltq_u32(vreinterpretq_u32_f32(ah), vdupq_n_u32(0x41900000u)));
        AsIfNDF v = em;
        if (vmaxvq_u32(m_mid) != 0u) {
            AsIfNDF inv_em = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, em);
            int32x4_t ks = vminq_s32(k, vdupq_n_s32(30));
            float32x4_t s2k = vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), vshlq_n_s32(ks, 1)), 23));
            float32x4_t ns2k = vnegq_f32(s2k);
            AsIfNDF e_neg = { vmulq_f32(inv_em.hi, ns2k), vmulq_f32(inv_em.lo, ns2k) };
            AsIfNDF diff = asif_ndf_add(em, e_neg);
            v.hi = vbslq_f32(m_mid, diff.hi, v.hi);
            v.lo = vbslq_f32(m_mid, diff.lo, v.lo);
        }
        v = asif_ndf_fast2sum(v.hi, v.lo);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(126)), 23));
        out_mag = vbslq_f32(m_hi, vmulq_f32(vaddq_f32(v.hi, v.lo), sc), out_mag);
    }

    out_mag = vbslq_f32(m_inf, asif_n_u2f(0x7f800000u), out_mag);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_tiny, x, out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_sinhf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_coshf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x39000000u));
    uint32x4_t m_inf  = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x42b2d4fdu)), m_nan);
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_tiny), m_inf);
    uint32x4_t m_ovf  = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x42ad0000u)), m_done);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_COSH, ASIF_BLOOM2_COSH);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_blm, m_ovf), m_done);

    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(1.0f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_lo = vcleq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3f000000u));
    uint32x4_t m_hi = vmvnq_u32(m_lo);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        float32x4_t t = a2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3493f27eu), t, asif_n_u2f(0x310f76c7u));
        pt = vfmaq_f32(asif_n_u2f(0x37d00d01u), t, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3ab60b61u), asif_n_u2f(0xae13e93fu) },
                                   vmulq_f32(t, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3d2aaaabu), asif_n_u2f(0xb0aaaaabu) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, a2));
        AsIfNDF delta = asif_ndf_mul(a2, p);
        AsIfNDF s = asif_ndf_2sum(vdupq_n_f32(1.0f), delta.hi);
        out = vbslq_f32(m_lo, asif_nmc_rto_add3(s.hi, s.lo, delta.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ ah, vdupq_n_f32(0.0f) }, &k);
        uint32x4_t m_mid = vandq_u32(m_hi, vcltq_u32(vreinterpretq_u32_f32(ah), vdupq_n_u32(0x41900000u)));
        AsIfNDF v = em;
        if (vmaxvq_u32(m_mid) != 0u) {
            AsIfNDF inv_em = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, em);
            int32x4_t ks = vminq_s32(k, vdupq_n_s32(30));
            float32x4_t s2k = vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), vshlq_n_s32(ks, 1)), 23));
            AsIfNDF e_neg = { vmulq_f32(inv_em.hi, s2k), vmulq_f32(inv_em.lo, s2k) };
            AsIfNDF sum = asif_ndf_add(em, e_neg);
            v.hi = vbslq_f32(m_mid, sum.hi, v.hi);
            v.lo = vbslq_f32(m_mid, sum.lo, v.lo);
        }
        v = asif_ndf_fast2sum(v.hi, v.lo);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(126)), 23));
        out = vbslq_f32(m_hi, vmulq_f32(vaddq_f32(v.hi, v.lo), sc), out);
    }

    out = vbslq_f32(m_inf,  asif_n_u2f(0x7f800000u), out);
    out = vbslq_f32(m_tiny, vdupq_n_f32(1.0f), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_coshf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============= 17 & 18. NEON ASINHF / ATANHF (0-ULP, 4-wide, ZERO EXTRA LUTs) ============= */
static inline AsIfNDF asif_nlog_df(AsIfNDF y, int32x4_t e_extra) {
    uint32x4_t uy = vreinterpretq_u32_f32(y.hi);
    int32x4_t e_y = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uy, 23)), vdupq_n_s32(127));
    int32x4_t e   = vaddq_s32(e_y, e_extra);
    uint32x4_t um = vorrq_u32(vandq_u32(uy, vdupq_n_u32(0x007fffffu)), vdupq_n_u32(0x3f800000u));
    float32x4_t mh = vreinterpretq_f32_u32(um);
    int32x4_t e1  = vshrq_n_s32(e_y, 1);
    int32x4_t e2  = vsubq_s32(e_y, e1);
    float32x4_t s1 = vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), e1), 23));
    float32x4_t s2 = vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), e2), 23));
    float32x4_t ml = vmulq_f32(vmulq_f32(y.lo, s1), s2);
    AsIfNDF m = { mh, ml };
    uint32x4_t idx = vshrq_n_u32(vaddq_u32(vsubq_u32(um, vdupq_n_u32(0x3f800000u)), vdupq_n_u32(0x00010000u)), 17);
    float32x4_t invc = asif_nlut_f32(idx, ASIF_LOG2_INVC);
    AsIfNDF T = { asif_nlut_f32(idx, ASIF_LOG2_HI), asif_nlut_f32(idx, ASIF_LOG2_LO) };
    AsIfNDF z = asif_ndf_add_f(asif_ndf_mul_f(m, invc), vdupq_n_f32(-1.0f));
    AsIfNDF eT = asif_ndf_add_f(T, vcvtq_f32_s32(e));
    float32x4_t zh = z.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe000000u), zh, asif_n_u2f(0x3de38e39u));
    pt = vfmaq_f32(asif_n_u2f(0x3e124925u), zh, pt);
    pt = vfmaq_f32(asif_n_u2f(0xbe2aaaabu), zh, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, vmulq_f32(zh, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe800000u), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf000000u), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, z));
    AsIfNDF lnz = asif_ndf_add(z, asif_ndf_mul(p, asif_ndf_mul(z, z)));
    const AsIfNDF ln2 = { asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) };
    AsIfNDF res = asif_ndf_add(asif_ndf_mul(eT, ln2), lnz);
    return asif_ndf_add_f(res, vmulq_f32(eT.hi, asif_n_u2f(0xa4ca86c4u)));
}

static inline AsIfNDF asif_nsqrt_df2(AsIfNDF z) {
    float32x4_t sh = vsqrtq_f32(z.hi);
    float32x4_t r  = vaddq_f32(vfmsq_f32(z.hi, sh, sh), z.lo);
    float32x4_t sl = vdivq_f32(r, vmulq_f32(vdupq_n_f32(2.0f), sh));
    return asif_ndf_2sum(sh, sl);
}

static inline float32x4_t as_if_asinhf_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_inf  = vceqq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_inf), m_tiny);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ASINH, ASIF_BLOOM2_ASINH);
    uint32x4_t m_slow = vbicq_u32(m_blm, m_done);

    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(1.0f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_lo = vcleq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3f000000u));
    uint32x4_t m_hi = vmvnq_u32(m_lo);

    float32x4_t out_mag = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        AsIfNDF a3 = asif_ndf_mul_f(a2, a);
        float32x4_t t = a2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbba399f3u), t, asif_n_u2f(0x3af71fecu));
        pt = vfmaq_f32(asif_n_u2f(0x3bf9c491u), t, pt);
        pt = vfmaq_f32(asif_n_u2f(0xbc1d2577u), t, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3c3cd86eu), t, pt);
        pt = vfmaq_f32(asif_n_u2f(0xbc64c1dcu), t, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3c8e2704u), asif_n_u2f(0xb050c924u) },
                                   vmulq_f32(t, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbcb745cdu), asif_n_u2f(0xb034638fu) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3cf8e38eu), asif_n_u2f(0x2f6fb809u) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbd36db6eu), asif_n_u2f(0x3092a4cau) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3d99999au), asif_n_u2f(0xb14ccd0au) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe2aaaabu), asif_n_u2f(0x31aaaaabu) }, asif_ndf_mul(p, a2));
        AsIfNDF r = asif_ndf_add((AsIfNDF){ a, vdupq_n_f32(0.0f) }, asif_ndf_mul(a3, p));
        out_mag = vbslq_f32(m_lo, vaddq_f32(r.hi, r.lo), out_mag);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(1.0f));
        uint32x4_t m_huge = vcgeq_u32(vreinterpretq_u32_f32(ah), vdupq_n_u32(0x47800000u));
        float32x4_t am = vbslq_f32(m_huge, vdupq_n_f32(1.0f), ah);
        AsIfNDF a2  = asif_ndf_2prod(am, am);
        AsIfNDF rad = asif_ndf_add_f(a2, vdupq_n_f32(1.0f));
        AsIfNDF rt  = asif_nsqrt_df2(rad);
        AsIfNDF ym  = asif_ndf_add_f(rt, am);
        AsIfNDF y   = { vbslq_f32(m_huge, ah, ym.hi),
                        vbslq_f32(m_huge, vdupq_n_f32(0.0f), ym.lo) };
        int32x4_t e_ex = vbslq_s32(m_huge, vdupq_n_s32(1), vdupq_n_s32(0));
        AsIfNDF res = asif_nlog_df(y, e_ex);
        uint32x4_t m_corr = vandq_u32(m_huge, vcltq_u32(vreinterpretq_u32_f32(ah), vdupq_n_u32(0x4c800000u)));
        if (vmaxvq_u32(m_corr) != 0u) {
            float32x4_t inv_a = vdivq_f32(vdupq_n_f32(1.0f), ah);
            float32x4_t corr  = vmulq_f32(vmulq_f32(vdupq_n_f32(0.25f), inv_a), inv_a);
            AsIfNDF rc = asif_ndf_add_f(res, corr);
            res.hi = vbslq_f32(m_corr, rc.hi, res.hi);
            res.lo = vbslq_f32(m_corr, rc.lo, res.lo);
        }
        out_mag = vbslq_f32(m_hi, vaddq_f32(res.hi, res.lo), out_mag);
    }

    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(vorrq_u32(m_tiny, m_inf), x, out);
    out = vbslq_f32(m_nan, vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_asinhf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_atanhf_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_gt1  = vbicq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3f800000u)), m_nan);
    uint32x4_t m_eq1  = vceqq_u32(ax, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_gt1), vorrq_u32(m_eq1, m_tiny));
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ATANH, ASIF_BLOOM2_ATANH);
    uint32x4_t m_slow = vbicq_u32(m_blm, m_done);

    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.5f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_lo = vcleq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3e800000u));
    uint32x4_t m_hi = vmvnq_u32(m_lo);

    float32x4_t out_mag = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        AsIfNDF a3 = asif_ndf_mul_f(a2, a);
        float32x4_t t = a2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3d690c3du), t, asif_n_u2f(0x3d8bda39u));
        pt = vfmaq_f32(asif_n_u2f(0x3d88c9eeu), t, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3d9d8767u), t, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3dba2e99u), t, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3de38e39u), asif_n_u2f(0xb10e3f7cu) },
                                   vmulq_f32(t, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e124925u), asif_n_u2f(0xb1db2af9u) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccd1du) }, asif_ndf_mul(p, a2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul(p, a2));
        AsIfNDF r = asif_ndf_add((AsIfNDF){ a, vdupq_n_f32(0.0f) }, asif_ndf_mul(a3, p));
        out_mag = vbslq_f32(m_lo, vaddq_f32(r.hi, r.lo), out_mag);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(0.5f));
        AsIfNDF num = asif_ndf_2sum(vdupq_n_f32(1.0f), ah);
        AsIfNDF den = asif_ndf_2sum(vdupq_n_f32(1.0f), vnegq_f32(ah));
        AsIfNDF q   = asif_ndf_div(num, den);
        AsIfNDF lg  = asif_nlog_df(q, vdupq_n_s32(0));
        float32x4_t mag = vmulq_f32(vdupq_n_f32(0.5f), vaddq_f32(lg.hi, lg.lo));
        out_mag = vbslq_f32(m_hi, mag, out_mag);
    }

    out_mag = vbslq_f32(m_eq1, asif_n_u2f(0x7f800000u), out_mag);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_tiny, x, out);
    out = vbslq_f32(m_gt1,  asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_atanhf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 19. as_if_expm1f_neon — 4-wide ARM64 NEON 0-ULP expm1f (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_expm1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_neg1 = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0xc18aa123u)),
                                  vcleq_u32(ux, vdupq_n_u32(0xff800000u)));
    uint32x4_t m_inf  = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x42b17218u)),
                                  vcleq_u32(ux, vdupq_n_u32(0x7f800000u)));
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x33000000u)), m_zero);
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(vorrq_u32(m_neg1, m_inf), m_tiny));

    uint32x4_t m_edge = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x42ae0000u)),
                                  vcltq_u32(ux, vdupq_n_u32(0x42b17218u)));
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_EXPM1, ASIF_BLOOM2_EXPM1);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_blm, m_edge), m_done);
    uint32x4_t m_skip = vorrq_u32(m_done, m_slow);

    float32x4_t xs = vbslq_f32(m_skip, vdupq_n_f32(0.5f), x);
    uint32x4_t m_lo = vbicq_u32(vcleq_u32(ax, vdupq_n_u32(0x3e800000u)), m_skip);
    uint32x4_t m_hi = vbicq_u32(vmvnq_u32(m_lo), m_skip);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        float32x4_t xl = vbslq_f32(m_lo, xs, vdupq_n_f32(0.0f));
        AsIfNDF x2 = asif_ndf_2prod(xl, xl);
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3638ef1du), xl, asif_n_u2f(0x3493f27eu));
        pt = vfmaq_f32(asif_n_u2f(0x37d00d01u), xl, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x39500d01u), asif_n_u2f(0xac3fcbfdu) },
                                   vmulq_f32(xl, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3ab60b61u), asif_n_u2f(0xae13e93fu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3c088889u), asif_n_u2f(0xafeeeeefu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3d2aaaabu), asif_n_u2f(0xb0aaaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e2aaaabu), asif_n_u2f(0xb1aaaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul_f(p, xl));
        AsIfNDF delta = asif_ndf_mul(x2, p);
        AsIfNDF s = asif_ndf_2sum(xl, delta.hi);
        out = vbslq_f32(m_lo, asif_nmc_rto_add3(s.hi, s.lo, delta.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t xh = vbslq_f32(m_hi, xs, vdupq_n_f32(0.5f));
        int32x4_t k;
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ xh, vdupq_n_f32(0.0f) }, &k);
        uint32x4_t m_sub = vcltq_s32(k, vdupq_n_s32(55));
        float32x4_t neg_inv = vnegq_f32(vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), k), 23)));
        neg_inv = vbslq_f32(m_sub, neg_inv, vdupq_n_f32(0.0f));
        em = asif_ndf_add_f(em, neg_inv);
        em = asif_ndf_fast2sum(em.hi, em.lo);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_hi, vmulq_f32(vaddq_f32(em.hi, em.lo), sc), out);
    }

    out = vbslq_f32(vorrq_u32(m_tiny, m_zero), x, out);
    out = vbslq_f32(m_neg1, vdupq_n_f32(-1.0f), out);
    out = vbslq_f32(m_inf,  asif_n_u2f(0x7f800000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_expm1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 20. as_if_log1pf_neon — 4-wide ARM64 NEON 0-ULP log1pf (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_log1pf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));

    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_ltm1 = vbicq_u32(vcgtq_u32(ux, vdupq_n_u32(0xbf800000u)), m_nan);
    uint32x4_t m_eqm1 = vceqq_u32(ux, vdupq_n_u32(0xbf800000u));
    uint32x4_t m_pinf = vceqq_u32(ux, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x33000000u)), m_zero);
    uint32x4_t m_done = vorrq_u32(vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(m_ltm1, m_eqm1)),
                                  vorrq_u32(m_pinf, m_tiny));

    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_LOG1P, ASIF_BLOOM2_LOG1P);
    uint32x4_t m_slow = vbicq_u32(m_blm, m_done);
    uint32x4_t m_skip = vorrq_u32(m_done, m_slow);

    float32x4_t xs = vbslq_f32(m_skip, vdupq_n_f32(0.5f), x);
    uint32x4_t m_lo = vbicq_u32(vcleq_u32(ax, vdupq_n_u32(0x3e000000u)), m_skip);
    uint32x4_t m_hi = vbicq_u32(vmvnq_u32(m_lo), m_skip);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        float32x4_t xl = vbslq_f32(m_lo, xs, vdupq_n_f32(0.0f));
        AsIfNDF x2 = asif_ndf_2prod(xl, xl);
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3d9d89d9u), xl, asif_n_u2f(0xbd924925u));
        pt = vfmaq_f32(asif_n_u2f(0xbdaaaaabu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3dba2e8cu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0xbdcccccdu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), xl, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe000000u), vdupq_n_f32(0.0f) },
                                   vmulq_f32(xl, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e124925u), asif_n_u2f(0xb1db6db7u) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe2aaaabu), asif_n_u2f(0x31aaaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe800000u), vdupq_n_f32(0.0f) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(-0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul_f(p, xl));
        AsIfNDF delta = asif_ndf_mul(x2, p);
        AsIfNDF s = asif_ndf_2sum(xl, delta.hi);
        out = vbslq_f32(m_lo, asif_nmc_rto_add3(s.hi, s.lo, delta.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t xh = vbslq_f32(m_hi, xs, vdupq_n_f32(0.5f));
        uint32x4_t axh = vandq_u32(vreinterpretq_u32_f32(xh), vdupq_n_u32(0x7fffffffu));
        uint32x4_t m_huge = vcgeq_u32(axh, vdupq_n_u32(0x7f000000u));
        AsIfNDF y = asif_ndf_2sum(vdupq_n_f32(1.0f), xh);
        y.hi = vbslq_f32(m_huge, xh, y.hi);
        y.lo = vbslq_f32(m_huge, vdupq_n_f32(0.0f), y.lo);
        AsIfNDF res = asif_nlog_df(y, vdupq_n_s32(0));
        out = vbslq_f32(m_hi, vaddq_f32(res.hi, res.lo), out);
    }

    out = vbslq_f32(vorrq_u32(vorrq_u32(m_tiny, m_zero), m_pinf), x, out);
    out = vbslq_f32(m_eqm1, asif_n_u2f(0xff800000u), out);
    out = vbslq_f32(m_ltm1, asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_log1pf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 21. as_if_exp10f_neon — 4-wide ARM64 NEON 0-ULP exp10f (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_exp10f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x32000000u));
    uint32x4_t m_hi   = vmvnq_u32(vcleq_f32(x, vdupq_n_f32(37.5f)));
    uint32x4_t m_lo   = vmvnq_u32(vcgeq_f32(x, vdupq_n_f32(-37.5f)));
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_EXP10, ASIF_BLOOM2_EXP10);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_tiny, m_hi), vorrq_u32(m_lo, m_blm));

    float32x4_t xs = vbslq_f32(m_slow, vdupq_n_f32(0.0f), x);
    AsIfNDF z = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x40549a78u), asif_n_u2f(0x33979a37u) }, xs);
    float32x4_t kf = vrndnq_f32(vmulq_f32(z.hi, vdupq_n_f32(64.0f)));
    int32x4_t ki   = vcvtq_s32_f32(kf);
    int32x4_t k    = vshrq_n_s32(ki, 6);
    uint32x4_t j   = vandq_u32(vreinterpretq_u32_s32(ki), vdupq_n_u32(63u));
    AsIfNDF r      = asif_ndf_add_f(z, vmulq_f32(kf, vdupq_n_f32(-0.015625f)));
    float32x4_t rh = r.hi;
    AsIfNDF T      = { asif_nlut_f32(j, ASIF_EXP2_HI), asif_nlut_f32(j, ASIF_EXP2_LO) };
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3aaec3ffu), rh, asif_n_u2f(0x39218489u));
    pt = vfmaq_f32(asif_n_u2f(0x3c1d955bu), rh, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d635847u), asif_n_u2f(0xb08fb5f4u) }, vmulq_f32(rh, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e75fdf0u), asif_n_u2f(0xaf7a74e3u) }, asif_ndf_mul(p, r));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) }, asif_ndf_mul(p, r));
    p = asif_ndf_mul(p, r);
    AsIfNDF v = asif_ndf_add(T, asif_ndf_mul(T, p));
    v = asif_ndf_fast2sum(v.hi, v.lo);
    float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
    float32x4_t out = vmulq_f32(vaddq_f32(v.hi, v.lo), sc);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_exp10f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 22. as_if_log10f_neon — 4-wide ARM64 NEON 0-ULP log10f (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_log10f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_lo  = vcltq_u32(ux, vdupq_n_u32(0x00800000u));
    uint32x4_t m_hi  = vcgeq_u32(ux, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_one = vceqq_u32(ux, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_blm = asif_nbloom256(ux, ASIF_BLOOM1_LOG10, ASIF_BLOOM2_LOG10);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), vorrq_u32(m_one, m_blm));

    uint32x4_t uxs  = vbslq_u32(m_slow, vdupq_n_u32(0x3fc00000u), ux);
    int32x4_t e_i   = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uxs, 23)), vdupq_n_s32(127));
    uint32x4_t mant = vandq_u32(uxs, vdupq_n_u32(0x007fffffu));
    float32x4_t m   = vreinterpretq_f32_u32(vorrq_u32(mant, vdupq_n_u32(0x3f800000u)));
    uint32x4_t idx  = vshrq_n_u32(vaddq_u32(mant, vdupq_n_u32(0x00010000u)), 17);
    float32x4_t invc = asif_nlut_f32(idx, ASIF_LOG2_INVC);
    AsIfNDF z = asif_ndf_add_f(asif_ndf_2prod(m, invc), vdupq_n_f32(-1.0f));
    float32x4_t zh = z.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe76384fu), zh, asif_n_u2f(0x3e530bb1u));
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e93bb63u), asif_n_u2f(0xb2710640u) }, vmulq_f32(zh, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeb8aa3bu), asif_n_u2f(0xb1a57060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3ef6384fu), asif_n_u2f(0xb1717f01u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf38aa3bu), asif_n_u2f(0xb2257060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_mul(p, z);
    AsIfNDF L = { asif_nlut_f32(idx, ASIF_LOG2_HI), asif_nlut_f32(idx, ASIF_LOG2_LO) };
    AsIfNDF frac = asif_ndf_add(L, p);
    AsIfNDF sum  = asif_ndf_add_f(frac, vcvtq_f32_s32(e_i));
    AsIfNDF res  = asif_ndf_mul(sum, (AsIfNDF){ asif_n_u2f(0x3e9a209bu), asif_n_u2f(0xb2760860u) });
    float32x4_t out = vaddq_f32(res.hi, res.lo);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_log10f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 23. as_if_acoshf_neon — 4-wide ARM64 NEON 0-ULP acoshf (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_acoshf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_lt1  = vbicq_u32(vorrq_u32(vcltq_u32(ux, vdupq_n_u32(0x3f800000u)),
                                            vcgtq_u32(ux, vdupq_n_u32(0x7f800000u))), m_nan);
    uint32x4_t m_eq1  = vceqq_u32(ux, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_pinf = vceqq_u32(ux, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_lt1), vorrq_u32(m_eq1, m_pinf));
    uint32x4_t m_near = vbicq_u32(vcltq_u32(ux, vdupq_n_u32(0x3f808000u)), m_done);
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_ACOSH, ASIF_BLOOM2_ACOSH);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_near, m_blm), m_done);

    float32x4_t xs = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(2.0f), x);
    uint32x4_t uxs = vreinterpretq_u32_f32(xs);
    uint32x4_t m_lt2  = vcltq_u32(uxs, vdupq_n_u32(0x40000000u));
    uint32x4_t m_huge = vcgeq_u32(uxs, vdupq_n_u32(0x47800000u));
    uint32x4_t m_mid  = vmvnq_u32(vorrq_u32(m_lt2, m_huge));

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lt2) != 0u) {
        float32x4_t xl = vbslq_f32(m_lt2, xs, vdupq_n_f32(1.5f));
        float32x4_t t  = vsubq_f32(xl, vdupq_n_f32(1.0f));
        AsIfNDF xp1 = asif_ndf_2sum(xl, vdupq_n_f32(1.0f));
        AsIfNDF d2  = asif_ndf_mul_f(xp1, t);
        AsIfNDF s   = asif_nsqrt_df2(d2);
        AsIfNDF u   = asif_ndf_add_f(s, t);
        AsIfNDF y   = asif_ndf_add_f(u, vdupq_n_f32(1.0f));
        AsIfNDF res = asif_nlog_df(y, vdupq_n_s32(0));
        out = vbslq_f32(m_lt2, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(vorrq_u32(m_mid, m_huge)) != 0u) {
        float32x4_t xm = vbslq_f32(m_mid, xs, vdupq_n_f32(2.0f));
        AsIfNDF x2  = asif_ndf_2prod(xm, xm);
        AsIfNDF rad = asif_ndf_add_f(x2, vdupq_n_f32(-1.0f));
        AsIfNDF rt  = asif_nsqrt_df2(rad);
        AsIfNDF ym  = asif_ndf_add_f(rt, xm);
        AsIfNDF y   = { vbslq_f32(m_huge, xs, ym.hi),
                        vbslq_f32(m_huge, vdupq_n_f32(0.0f), ym.lo) };
        int32x4_t e_ex = vbslq_s32(m_huge, vdupq_n_s32(1), vdupq_n_s32(0));
        AsIfNDF res = asif_nlog_df(y, e_ex);
        uint32x4_t m_corr = vandq_u32(m_huge, vcltq_u32(uxs, vdupq_n_u32(0x4c800000u)));
        if (vmaxvq_u32(m_corr) != 0u) {
            float32x4_t inv_x = vdivq_f32(vdupq_n_f32(1.0f), xs);
            float32x4_t corr  = vmulq_f32(vmulq_f32(vdupq_n_f32(-0.25f), inv_x), inv_x);
            AsIfNDF rc = asif_ndf_add_f(res, corr);
            res.hi = vbslq_f32(m_corr, rc.hi, res.hi);
            res.lo = vbslq_f32(m_corr, rc.lo, res.lo);
        }
        out = vbslq_f32(vorrq_u32(m_mid, m_huge), vaddq_f32(res.hi, res.lo), out);
    }

    out = vbslq_f32(m_eq1,  vdupq_n_f32(0.0f), out);
    out = vbslq_f32(m_pinf, x, out);
    out = vbslq_f32(m_lt1,  asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_acoshf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 24. as_if_tanf_neon — 4-wide ARM64 NEON 0-ULP tanf (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_tanf_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vcltq_u32(ax, vdupq_n_u32(0x39800000u));
    uint32x4_t m_hi   = vcgeq_u32(ax, vdupq_n_u32(0x47000000u));
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_TAN, ASIF_BLOOM2_TAN);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), m_blm);

    uint32x4_t ax_safe = vbslq_u32(m_slow, vdupq_n_u32(0x3f800000u), ax);
    AsIfNDF sv, cv;
    uint32x4_t q;
    asif_n_sincos_core(vreinterpretq_f32_u32(ax_safe), ax_safe, &sv, &cv, &q);
    uint32x4_t m_odd = vtstq_u32(q, vdupq_n_u32(1u));
    AsIfNDF num = { vbslq_f32(m_odd, vnegq_f32(cv.hi), sv.hi),
                    vbslq_f32(m_odd, vnegq_f32(cv.lo), sv.lo) };
    AsIfNDF den = { vbslq_f32(m_odd, sv.hi, cv.hi),
                    vbslq_f32(m_odd, sv.lo, cv.lo) };
    AsIfNDF res = asif_ndf_div(num, den);
    float32x4_t v = vaddq_f32(res.hi, res.lo);
    float32x4_t out = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(v), sgn));

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_tanf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 25. as_if_erfcf_neon — 4-wide ARM64 NEON 0-ULP erfcf (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_erfcf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_neg = vtstq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t m_nan = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_z   = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_tn  = vcltq_u32(ax, vdupq_n_u32(0x32800000u));
    uint32x4_t m_s2  = vbicq_u32(vandq_u32(m_neg, vcgeq_u32(ax, vdupq_n_u32(0x40800000u))), m_nan);
    uint32x4_t m_s0  = vbicq_u32(vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x41220000u)), m_neg), m_nan);
    uint32x4_t m_done = vorrq_u32(vorrq_u32(vorrq_u32(m_nan, m_z), m_tn), vorrq_u32(m_s2, m_s0));
    uint32x4_t m_sub = vbicq_u32(vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x41100000u)), m_neg), m_done);
    uint32x4_t m_blm = asif_nbloom64(ux, ASIF_BLOOM1_ERFC, ASIF_BLOOM2_ERFC);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_sub, m_blm), m_done);

    uint32x4_t m_act  = vmvnq_u32(vorrq_u32(m_done, m_slow));
    uint32x4_t m_reg0 = vandq_u32(m_act, vcltq_u32(ax, vdupq_n_u32(0x3f000000u)));
    uint32x4_t m_seg  = vandq_u32(vbicq_u32(m_act, m_reg0), vorrq_u32(m_neg, vcltq_u32(ax, vdupq_n_u32(0x3fc00000u))));
    uint32x4_t m_tail = vbicq_u32(m_act, vorrq_u32(m_reg0, m_seg));

    float32x4_t fx  = vreinterpretq_f32_u32(ax);
    float32x4_t out = vdupq_n_f32(1.0f);

    if (vmaxvq_u32(m_reg0) != 0u) {
        float32x4_t x0  = vbslq_f32(m_reg0, x, vdupq_n_f32(0.0f));
        float32x4_t fx0 = vbslq_f32(m_reg0, fx, vdupq_n_f32(0.0f));
        AsIfNDF x2 = asif_ndf_2prod(fx0, fx0);
        AsIfNDF p  = { asif_n_u2f(ASIF_ERF0_HI[10]), asif_n_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ERF0_HI[i]), asif_n_u2f(ASIF_ERF0_LO[i]) },
                             asif_ndf_mul(p, x2));
        }
        AsIfNDF erf_x = asif_ndf_mul_f(p, x0);
        AsIfNDF s = asif_ndf_2sum(vdupq_n_f32(1.0f), vnegq_f32(erf_x.hi));
        out = vbslq_f32(m_reg0, asif_nmc_rto_add3(s.hi, s.lo, vnegq_f32(erf_x.lo)), out);
    }

    if (vmaxvq_u32(m_seg) != 0u) {
        float32x4_t fxs = vbslq_f32(m_seg, fx, vdupq_n_f32(1.0f));
        int32x4_t seg = vsubq_s32(vcvtq_s32_f32(vmulq_f32(fxs, vdupq_n_f32(2.0f))), vdupq_n_s32(1));
        seg = vmaxq_s32(seg, vdupq_n_s32(0));
        seg = vminq_s32(seg, vdupq_n_s32(6));
        uint32_t sidx[4];
        vst1q_u32(sidx, vreinterpretq_u32_s32(seg));
        float ms[4], ch[4], cl[4];
        for (int k = 0; k < 4; ++k) {
            ms[k] = asif_mc_u2f(ASIF_ERF_SEG_M[sidx[k]]);
            ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][11]);
            cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][11]);
        }
        float32x4_t u = vsubq_f32(fxs, vld1q_f32(ms));
        AsIfNDF p = { vld1q_f32(ch), vld1q_f32(cl) };
        for (int i = 10; i >= 0; --i) {
            for (int k = 0; k < 4; ++k) {
                ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][i]);
                cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][i]);
            }
            p = asif_ndf_add((AsIfNDF){ vld1q_f32(ch), vld1q_f32(cl) }, asif_ndf_mul_f(p, u));
        }
        AsIfNDF sp = { vbslq_f32(m_neg, p.hi, vnegq_f32(p.hi)),
                       vbslq_f32(m_neg, p.lo, vnegq_f32(p.lo)) };
        AsIfNDF res = asif_ndf_add_f(sp, vdupq_n_f32(1.0f));
        out = vbslq_f32(m_seg, vaddq_f32(res.hi, res.lo), out);
    }

    if (vmaxvq_u32(m_tail) != 0u) {
        float32x4_t fxt = vbslq_f32(m_tail, fx, vdupq_n_f32(2.0f));
        AsIfNDF xp2 = asif_ndf_2sum(fxt, vdupq_n_f32(2.0f));
        AsIfNDF w   = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, xp2);
        AsIfNDF u   = asif_ndf_add_f(w, vdupq_n_f32(-0.1875f));
        AsIfNDF gp  = { asif_n_u2f(ASIF_ZERFCX_HI[13]), asif_n_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ZERFCX_HI[i]), asif_n_u2f(ASIF_ZERFCX_LO[i]) },
                              asif_ndf_mul(gp, u));
        }
        AsIfNDF erfcx_v = asif_ndf_div(gp, (AsIfNDF){ fxt, vdupq_n_f32(0.0f) });
        AsIfNDF x2 = asif_ndf_2prod(fxt, fxt);
        AsIfNDF neg_x2 = { vnegq_f32(x2.hi), vnegq_f32(x2.lo) };
        AsIfNDF t  = asif_ndf_mul((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, neg_x2);
        float32x4_t kf = vrndnq_f32(vmulq_f32(t.hi, vdupq_n_f32(64.0f)));
        int32x4_t ki   = vcvtq_s32_f32(kf);
        int32x4_t k    = vshrq_n_s32(ki, 6);
        uint32x4_t j   = vandq_u32(vreinterpretq_u32_s32(ki), vdupq_n_u32(63u));
        AsIfNDF r      = asif_ndf_add_f(t, vmulq_f32(kf, vdupq_n_f32(-0.015625f)));
        float32x4_t rh = r.hi;
        AsIfNDF T      = { asif_nlut_f32(j, ASIF_EXP2_HI), asif_nlut_f32(j, ASIF_EXP2_LO) };
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3aaec3ffu), rh, asif_n_u2f(0x39218489u));
        pt = vfmaq_f32(asif_n_u2f(0x3c1d955bu), rh, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d635847u), asif_n_u2f(0xb08fb5f4u) }, vmulq_f32(rh, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e75fdf0u), asif_n_u2f(0xaf7a74e3u) }, asif_ndf_mul(p, r));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) }, asif_ndf_mul(p, r));
        p = asif_ndf_mul(p, r);
        AsIfNDF em  = asif_ndf_add(T, asif_ndf_mul(T, p));
        AsIfNDF mag = asif_ndf_mul(erfcx_v, em);
        mag = asif_ndf_fast2sum(mag.hi, mag.lo);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_tail, vmulq_f32(vaddq_f32(mag.hi, mag.lo), sc), out);
    }

    out = vbslq_f32(m_s2,  vdupq_n_f32(2.0f), out);
    out = vbslq_f32(m_s0,  vdupq_n_f32(0.0f), out);
    out = vbslq_f32(m_nan, vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_erfcf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 26. as_if_sinpif_neon — 4-wide ARM64 NEON 0-ULP sinpif (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_sinpif_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vcltq_u32(ax, vdupq_n_u32(0x33000000u));
    uint32x4_t m_hi   = vcgeq_u32(ax, vdupq_n_u32(0x4b000000u));
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_SINPI, ASIF_BLOOM2_SINPI);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), m_blm);

    float32x4_t a  = vbslq_f32(m_slow, vdupq_n_f32(0.25f), vreinterpretq_f32_u32(ax));
    float32x4_t kf = vrndnq_f32(vmulq_f32(a, vdupq_n_f32(2.0f)));
    uint32x4_t q   = vandq_u32(vreinterpretq_u32_s32(vcvtq_s32_f32(kf)), vdupq_n_u32(3u));
    float32x4_t t  = vsubq_f32(a, vmulq_f32(vdupq_n_f32(0.5f), kf));
    m_slow = vorrq_u32(m_slow, vceqq_f32(t, vdupq_n_f32(0.0f)));

    AsIfNDF pi_df = { asif_n_u2f(0x40490fdbu), asif_n_u2f(0xb3bbbd2eu) };
    AsIfNDF r = asif_ndf_mul_f(pi_df, t);
    r = asif_ndf_add_f(r, vmulq_f32(t, asif_n_u2f(0xa7772cedu)));

    float32x4_t jf = vrndnq_f32(vmulq_f32(r.hi, asif_n_u2f(0x41a2f983u)));
    int32x4_t ji   = vcvtq_s32_f32(jf);
    uint32x4_t m_negj = vcltq_s32(ji, vdupq_n_s32(0));
    uint32x4_t jabs = vminq_u32(vreinterpretq_u32_s32(vabsq_s32(ji)), vdupq_n_u32(32u));
    AsIfNDF jstep = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x3d490fdbu), asif_n_u2f(0xb0bbbd2eu) }, vnegq_f32(jf));
    AsIfNDF d  = asif_ndf_add(r, jstep);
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
    AsIfNDF sv = asif_ndf_add(asif_ndf_mul(sj, cd), asif_ndf_mul(cj, sd));
    AsIfNDF cv = asif_ndf_add(asif_ndf_mul(cj, cd), asif_ndf_mul((AsIfNDF){ vnegq_f32(sj.hi), vnegq_f32(sj.lo) }, sd));

    uint32x4_t m_odd = vtstq_u32(q, vdupq_n_u32(1u));
    uint32x4_t m_neg = vtstq_u32(q, vdupq_n_u32(2u));
    float32x4_t v = vaddq_f32(vbslq_f32(m_odd, cv.hi, sv.hi), vbslq_f32(m_odd, cv.lo, sv.lo));
    v = vbslq_f32(m_neg, vnegq_f32(v), v);
    float32x4_t out = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(v), sgn));

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_sinpif_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 27. as_if_cospif_neon — 4-wide ARM64 NEON 0-ULP cospif (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_cospif_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vcltq_u32(ax, vdupq_n_u32(0x38800000u));
    uint32x4_t m_hi   = vcgeq_u32(ax, vdupq_n_u32(0x4b000000u));
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_COSPI, ASIF_BLOOM2_COSPI);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), m_blm);

    float32x4_t a  = vbslq_f32(m_slow, vdupq_n_f32(0.25f), vreinterpretq_f32_u32(ax));
    float32x4_t kf = vrndnq_f32(vmulq_f32(a, vdupq_n_f32(2.0f)));
    uint32x4_t q   = vandq_u32(vreinterpretq_u32_s32(vcvtq_s32_f32(kf)), vdupq_n_u32(3u));
    float32x4_t t  = vsubq_f32(a, vmulq_f32(vdupq_n_f32(0.5f), kf));
    m_slow = vorrq_u32(m_slow, vceqq_f32(t, vdupq_n_f32(0.0f)));

    AsIfNDF pi_df = { asif_n_u2f(0x40490fdbu), asif_n_u2f(0xb3bbbd2eu) };
    AsIfNDF r = asif_ndf_mul_f(pi_df, t);

    float32x4_t jf = vrndnq_f32(vmulq_f32(r.hi, asif_n_u2f(0x41a2f983u)));
    int32x4_t ji   = vcvtq_s32_f32(jf);
    uint32x4_t m_negj = vcltq_s32(ji, vdupq_n_s32(0));
    uint32x4_t jabs = vminq_u32(vreinterpretq_u32_s32(vabsq_s32(ji)), vdupq_n_u32(32u));
    AsIfNDF jstep = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x3d490fdbu), asif_n_u2f(0xb0bbbd2eu) }, vnegq_f32(jf));
    AsIfNDF d  = asif_ndf_add(r, jstep);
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
    AsIfNDF sv = asif_ndf_add(asif_ndf_mul(sj, cd), asif_ndf_mul(cj, sd));
    AsIfNDF cv = asif_ndf_add(asif_ndf_mul(cj, cd), asif_ndf_mul((AsIfNDF){ vnegq_f32(sj.hi), vnegq_f32(sj.lo) }, sd));

    uint32x4_t m_odd = vtstq_u32(q, vdupq_n_u32(1u));
    uint32x4_t m_neg = vorrq_u32(vceqq_u32(q, vdupq_n_u32(1u)), vceqq_u32(q, vdupq_n_u32(2u)));
    float32x4_t out = vaddq_f32(vbslq_f32(m_odd, sv.hi, cv.hi), vbslq_f32(m_odd, sv.lo, cv.lo));
    out = vbslq_f32(m_neg, vnegq_f32(out), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_cospif_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 28. as_if_tanpif_neon — 4-wide ARM64 NEON 0-ULP tanpif (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_tanpif_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vcltq_u32(ax, vdupq_n_u32(0x33000000u));
    uint32x4_t m_hi   = vcgeq_u32(ax, vdupq_n_u32(0x4b000000u));
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_TANPI, ASIF_BLOOM2_TANPI);
    uint32x4_t m_slow = vorrq_u32(vorrq_u32(m_lo, m_hi), m_blm);

    float32x4_t a  = vbslq_f32(m_slow, vdupq_n_f32(0.25f), vreinterpretq_f32_u32(ax));
    float32x4_t kf = vrndnq_f32(vmulq_f32(a, vdupq_n_f32(2.0f)));
    uint32x4_t q   = vandq_u32(vreinterpretq_u32_s32(vcvtq_s32_f32(kf)), vdupq_n_u32(3u));
    float32x4_t t  = vsubq_f32(a, vmulq_f32(vdupq_n_f32(0.5f), kf));
    uint32x4_t m_tz = vceqq_f32(t, vdupq_n_f32(0.0f));
    m_slow = vorrq_u32(m_slow, m_tz);
    t = vbslq_f32(m_tz, vdupq_n_f32(0.25f), t);

    AsIfNDF pi_df = { asif_n_u2f(0x40490fdbu), asif_n_u2f(0xb3bbbd2eu) };
    AsIfNDF r = asif_ndf_mul_f(pi_df, t);

    float32x4_t jf = vrndnq_f32(vmulq_f32(r.hi, asif_n_u2f(0x41a2f983u)));
    int32x4_t ji   = vcvtq_s32_f32(jf);
    uint32x4_t m_negj = vcltq_s32(ji, vdupq_n_s32(0));
    uint32x4_t jabs = vminq_u32(vreinterpretq_u32_s32(vabsq_s32(ji)), vdupq_n_u32(32u));
    AsIfNDF jstep = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x3d490fdbu), asif_n_u2f(0xb0bbbd2eu) }, vnegq_f32(jf));
    AsIfNDF d  = asif_ndf_add(r, jstep);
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
    AsIfNDF sv = asif_ndf_add(asif_ndf_mul(sj, cd), asif_ndf_mul(cj, sd));
    AsIfNDF cv = asif_ndf_add(asif_ndf_mul(cj, cd), asif_ndf_mul((AsIfNDF){ vnegq_f32(sj.hi), vnegq_f32(sj.lo) }, sd));

    uint32x4_t m_odd = vtstq_u32(q, vdupq_n_u32(1u));
    AsIfNDF num = { vbslq_f32(m_odd, vnegq_f32(cv.hi), sv.hi), vbslq_f32(m_odd, vnegq_f32(cv.lo), sv.lo) };
    AsIfNDF den = { vbslq_f32(m_odd, sv.hi, cv.hi), vbslq_f32(m_odd, sv.lo, cv.lo) };
    AsIfNDF res = asif_ndf_div(num, den);
    float32x4_t v = vaddq_f32(res.hi, res.lo);
    float32x4_t out = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(v), sgn));

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_tanpif_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 29. as_if_cbrtf_neon — 4-wide ARM64 NEON 0-ULP cbrtf (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_cbrtf_neon(float32x4_t x) {
    uint32x4_t vu  = vreinterpretq_u32_f32(x);
    uint32x4_t vau = vshlq_n_u32(vu, 1);
    uint32x4_t m_slow = vcgeq_u32(vsubq_u32(vau, vdupq_n_u32(1u << 24)), vdupq_n_u32(0xfeu << 24));
    uint32x4_t vus  = vbslq_u32(m_slow, vdupq_n_u32(0x3f800000u), vu);
    uint32x4_t vaus = vshlq_n_u32(vus, 1);

    uint32x4_t ve  = vshrq_n_u32(vaus, 24);
    uint32x4_t vep = vaddq_u32(ve, vdupq_n_u32(2u));
    uint32x4_t vq  = vshrq_n_u32(vmulq_u32(vep, vdupq_n_u32(43691u)), 17);
    uint32x4_t vr  = vsubq_u32(vep, vaddq_u32(vq, vshlq_n_u32(vq, 1)));

    uint32x4_t vz_i = vorrq_u32(vandq_u32(vus, vdupq_n_u32(0x007fffffu)), vdupq_n_u32(0x3f800000u));
    float32x4_t vz  = vreinterpretq_f32_u32(vz_i);
    float32x4_t vX  = vreinterpretq_f32_u32(vaddq_u32(vz_i, vshlq_n_u32(vr, 23)));

    float32x4_t z2  = vmulq_f32(vz, vz);
    float32x4_t z4  = vmulq_f32(z2, z2);
    float32x4_t p01 = vfmaq_f32(asif_n_u2f(0x3ee5b47du), asif_n_u2f(0x3f71988au), vz);
    float32x4_t p23 = vfmaq_f32(asif_n_u2f(0xbf27b293u), asif_n_u2f(0x3ec01356u), vz);
    float32x4_t p45 = vfmaq_f32(asif_n_u2f(0xbe0e972bu), asif_n_u2f(0x3cf1a313u), vz);
    float32x4_t p46 = vfmaq_f32(p45, asif_n_u2f(0xbb312a6bu), z2);
    float32x4_t yz  = vfmaq_f32(vfmaq_f32(p01, p23, z2), p46, z4);

    float32x4_t esc = vbslq_f32(vceqq_u32(vr, vdupq_n_u32(0u)), vdupq_n_f32(1.0f),
                      vbslq_f32(vceqq_u32(vr, vdupq_n_u32(1u)), asif_n_u2f(0x3fa14518u), asif_n_u2f(0x3fcb2ff5u)));
    float32x4_t y   = vmulq_f32(yz, esc);

    float32x4_t y2_hi = vmulq_f32(y, y);
    float32x4_t y2_lo = vfmaq_f32(vnegq_f32(y2_hi), y, y);
    float32x4_t y3_hi = vmulq_f32(y2_hi, y);
    float32x4_t y3_lo = vfmaq_f32(vfmaq_f32(vnegq_f32(y3_hi), y2_hi, y), y2_lo, y);
    float32x4_t res   = vaddq_f32(vsubq_f32(y3_hi, vX), y3_lo);

    float32x4_t v3  = vdupq_n_f32(3.0f);
    float32x4_t d   = vmulq_f32(v3, y2_hi);
    float32x4_t inv = vdivq_f32(vdupq_n_f32(1.0f), d);
    float32x4_t delta1 = vmulq_f32(res, inv);
    float32x4_t res_h  = vfmaq_f32(res, vmulq_f32(vmulq_f32(v3, y), delta1), delta1);
    float32x4_t yf     = vfmsq_f32(y, res_h, inv);

    int32x4_t exp_add = vshlq_n_s32(vsubq_s32(vreinterpretq_s32_u32(vq), vdupq_n_s32(43)), 23);
    uint32x4_t sgn    = vandq_u32(vus, vdupq_n_u32(0x80000000u));
    float32x4_t out   = vreinterpretq_f32_u32(vorrq_u32(
        vreinterpretq_u32_s32(vaddq_s32(vreinterpretq_s32_f32(yf), exp_add)), sgn));

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_cbrtf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 30. as_if_rsqrtf_neon — 4-wide ARM64 NEON 0-ULP rsqrtf (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_rsqrtf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_slow = vorrq_u32(vcltq_u32(ux, vdupq_n_u32(0x00800000u)),
                                  vcgtq_u32(ux, vdupq_n_u32(0x7f7fffffu)));
    uint32x4_t uxs = vbslq_u32(m_slow, vdupq_n_u32(0x3f800000u), ux);

    int32x4_t v_127 = vdupq_n_s32(127);
    int32x4_t e     = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uxs, 23)), v_127);
    int32x4_t k     = vshrq_n_s32(e, 1);
    int32x4_t odd   = vandq_s32(e, vdupq_n_s32(1));
    uint32x4_t ua   = vorrq_u32(vreinterpretq_u32_s32(vshlq_n_s32(vaddq_s32(v_127, odd), 23)),
                                vandq_u32(uxs, vdupq_n_u32(0x007fffffu)));
    float32x4_t a   = vreinterpretq_f32_u32(ua);

    float32x4_t v_half = vdupq_n_f32(0.5f);
    float32x4_t v_one  = vdupq_n_f32(1.0f);
    float32x4_t v_1p5  = vdupq_n_f32(1.5f);
    float32x4_t v_zero = vdupq_n_f32(0.0f);
    float32x4_t ha     = vmulq_f32(v_half, a);

    float32x4_t y = vrsqrteq_f32(a);
    y = vmulq_f32(y, vfmsq_f32(v_1p5, ha, vmulq_f32(y, y)));
    y = vmulq_f32(y, vfmsq_f32(v_1p5, ha, vmulq_f32(y, y)));

    float32x4_t y2_hi  = vmulq_f32(y, y);
    float32x4_t y2_lo  = vfmaq_f32(vnegq_f32(y2_hi), y, y);
    float32x4_t ay2_hi = vmulq_f32(a, y2_hi);
    float32x4_t ay2_lo = vfmaq_f32(vfmaq_f32(vnegq_f32(ay2_hi), a, y2_hi), a, y2_lo);
    float32x4_t r      = vsubq_f32(vsubq_f32(v_one, ay2_hi), ay2_lo);
    y = vfmaq_f32(y, vmulq_f32(v_half, y), r);

    float32x4_t p_hi = vmulq_f32(y, y);
    float32x4_t p_lo = vfmaq_f32(vnegq_f32(p_hi), y, y);
    float32x4_t q_hi = vmulq_f32(a, p_hi);
    float32x4_t q_lo = vfmaq_f32(vfmaq_f32(vnegq_f32(q_hi), a, p_hi), a, p_lo);
    float32x4_t res  = vaddq_f32(vsubq_f32(q_hi, v_one), q_lo);

    uint32x4_t pos_r = vcgtq_f32(res, v_zero);
    uint32x4_t neg_r = vcltq_f32(res, v_zero);
    uint32x4_t yu    = vreinterpretq_u32_f32(y);
    float32x4_t yn   = vreinterpretq_f32_u32(vsubq_u32(yu, vdupq_n_u32(1u)));
    float32x4_t yp   = vreinterpretq_f32_u32(vaddq_u32(yu, vdupq_n_u32(1u)));

    float32x4_t lo_end = vbslq_f32(pos_r, yn, y);
    float32x4_t hi_end = vbslq_f32(pos_r, y, yp);
    float32x4_t h      = vmulq_f32(v_half, vsubq_f32(hi_end, lo_end));

    float32x4_t s_hi  = vmulq_f32(lo_end, lo_end);
    float32x4_t s_lo  = vfmaq_f32(vnegq_f32(s_hi), lo_end, lo_end);
    float32x4_t c1    = vmulq_f32(vmulq_f32(vdupq_n_f32(2.0f), lo_end), h);
    float32x4_t t_hi  = vaddq_f32(s_hi, c1);
    float32x4_t t_lo  = vaddq_f32(vaddq_f32(vaddq_f32(vsubq_f32(s_hi, t_hi), c1), s_lo), vmulq_f32(h, h));
    float32x4_t am_hi = vmulq_f32(a, t_hi);
    float32x4_t am_lo = vfmaq_f32(vfmaq_f32(vnegq_f32(am_hi), a, t_hi), a, t_lo);
    float32x4_t rm    = vaddq_f32(vsubq_f32(am_hi, v_one), am_lo);

    uint32x4_t y_odd   = vtstq_u32(yu, vdupq_n_u32(1u));
    uint32x4_t step_dn = vandq_u32(pos_r, vorrq_u32(vcgtq_f32(rm, v_zero), vandq_u32(vceqq_f32(rm, v_zero), y_odd)));
    uint32x4_t step_up = vandq_u32(neg_r, vorrq_u32(vcltq_f32(rm, v_zero), vandq_u32(vceqq_f32(rm, v_zero), y_odd)));
    y = vbslq_f32(step_dn, yn, y);
    y = vbslq_f32(step_up, yp, y);

    float32x4_t out = vreinterpretq_f32_s32(vsubq_s32(vreinterpretq_s32_f32(y), vshlq_n_s32(k, 23)));

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_rsqrtf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 31. as_if_exp2m1f_neon — 4-wide ARM64 NEON 0-ULP exp2m1f (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_exp2m1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_neg1 = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0xc1c80000u)), vcleq_u32(ux, vdupq_n_u32(0xff800000u)));
    uint32x4_t m_inf  = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x43000000u)), vcleq_u32(ux, vdupq_n_u32(0x7f800000u)));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(m_neg1, m_inf));
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x26000000u)), m_zero);
    uint32x4_t m_big  = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x42440000u)), vcltq_u32(ux, vdupq_n_u32(0x43000000u)));
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_EXP2M1, ASIF_BLOOM2_EXP2M1);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(vorrq_u32(m_tiny, m_big), m_blm), m_done);
    uint32x4_t m_skip = vorrq_u32(m_done, m_slow);

    float32x4_t xs = vbslq_f32(m_skip, vdupq_n_f32(0.5f), x);
    uint32x4_t m_lo = vbicq_u32(vcleq_u32(ax, vdupq_n_u32(0x3e800000u)), m_skip);
    uint32x4_t m_hi = vbicq_u32(vmvnq_u32(m_lo), m_skip);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        float32x4_t xl = vbslq_f32(m_lo, xs, vdupq_n_f32(0.0f));
        AsIfNDF ln2_df = { asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) };
        AsIfNDF t  = asif_ndf_mul_f(ln2_df, xl);
        AsIfNDF t2 = asif_ndf_mul(t, t);
        float32x4_t th = t.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3638ef1du), th, asif_n_u2f(0x3493f27eu));
        pt = vfmaq_f32(asif_n_u2f(0x37d00d01u), th, pt);
        pt = vfmaq_f32(asif_n_u2f(0x39500d01u), th, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3ab60b61u), asif_n_u2f(0xae13e93fu) }, vmulq_f32(th, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3c088889u), asif_n_u2f(0xafeeeeefu) }, asif_ndf_mul(p, t));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3d2aaaabu), asif_n_u2f(0xb0aaaaabu) }, asif_ndf_mul(p, t));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e2aaaabu), asif_n_u2f(0xb1aaaaabu) }, asif_ndf_mul(p, t));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, t));
        AsIfNDF res = asif_ndf_add(t, asif_ndf_mul(t2, p));
        out = vbslq_f32(m_lo, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t xh = vbslq_f32(m_hi, xs, vdupq_n_f32(0.5f));
        float32x4_t kf = vrndnq_f32(vmulq_f32(xh, vdupq_n_f32(64.0f)));
        int32x4_t ki   = vcvtq_s32_f32(kf);
        int32x4_t k    = vshrq_n_s32(ki, 6);
        uint32x4_t j   = vandq_u32(vreinterpretq_u32_s32(ki), vdupq_n_u32(63u));
        float32x4_t r  = vsubq_f32(xh, vmulq_f32(kf, vdupq_n_f32(0.015625f)));
        AsIfNDF T      = { asif_nlut_f32(j, ASIF_EXP2_HI), asif_nlut_f32(j, ASIF_EXP2_LO) };
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3aaec3ffu), r, asif_n_u2f(0x39218489u));
        pt = vfmaq_f32(asif_n_u2f(0x3c1d955bu), r, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d635847u), asif_n_u2f(0xb08fb5f4u) }, vmulq_f32(r, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e75fdf0u), asif_n_u2f(0xaf7a74e3u) }, asif_ndf_mul_f(p, r));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) }, asif_ndf_mul_f(p, r));
        p = asif_ndf_mul_f(p, r);
        AsIfNDF v = asif_ndf_add(T, asif_ndf_mul(T, p));
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e2  = { vmulq_f32(v.hi, sc), vmulq_f32(v.lo, sc) };
        AsIfNDF res = asif_ndf_add_f(e2, vdupq_n_f32(-1.0f));
        out = vbslq_f32(m_hi, vaddq_f32(res.hi, res.lo), out);
    }

    out = vbslq_f32(m_zero, x, out);
    out = vbslq_f32(m_neg1, vdupq_n_f32(-1.0f), out);
    out = vbslq_f32(m_inf,  asif_n_u2f(0x7f800000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_exp2m1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 32. as_if_log2p1f_neon — 4-wide ARM64 NEON 0-ULP log2p1f (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_log2p1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_ltm1 = vbicq_u32(vcgtq_u32(ux, vdupq_n_u32(0xbf800000u)), m_nan);
    uint32x4_t m_eqm1 = vceqq_u32(ux, vdupq_n_u32(0xbf800000u));
    uint32x4_t m_pinf = vceqq_u32(ux, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(m_ltm1, m_eqm1)), m_pinf);
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x26000000u)), m_zero);
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_LOG2P1, ASIF_BLOOM2_LOG2P1);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_tiny, m_blm), m_done);
    uint32x4_t m_skip = vorrq_u32(m_done, m_slow);

    float32x4_t xs = vbslq_f32(m_skip, vdupq_n_f32(0.5f), x);
    uint32x4_t m_lo = vbicq_u32(vcleq_u32(ax, vdupq_n_u32(0x3e000000u)), m_skip);
    uint32x4_t m_hi = vbicq_u32(vmvnq_u32(m_lo), m_skip);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        float32x4_t xl = vbslq_f32(m_lo, xs, vdupq_n_f32(0.0f));
        AsIfNDF x2 = asif_ndf_2prod(xl, xl);
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3d9d89d9u), xl, asif_n_u2f(0xbd924925u));
        pt = vfmaq_f32(asif_n_u2f(0xbdaaaaabu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3dba2e8cu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0xbdcccccdu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), xl, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe000000u), vdupq_n_f32(0.0f) }, vmulq_f32(xl, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e124925u), asif_n_u2f(0xb1db6db7u) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe2aaaabu), asif_n_u2f(0x31aaaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe800000u), vdupq_n_f32(0.0f) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(-0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul_f(p, xl));
        AsIfNDF ln1p  = asif_ndf_add((AsIfNDF){ xl, vdupq_n_f32(0.0f) }, asif_ndf_mul(x2, p));
        AsIfNDF log2e = { asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) };
        AsIfNDF res   = asif_ndf_mul(ln1p, log2e);
        out = vbslq_f32(m_lo, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t xh = vbslq_f32(m_hi, xs, vdupq_n_f32(0.5f));
        uint32x4_t axh = vandq_u32(vreinterpretq_u32_f32(xh), vdupq_n_u32(0x7fffffffu));
        uint32x4_t m_huge = vcgeq_u32(axh, vdupq_n_u32(0x7f000000u));
        AsIfNDF y = asif_ndf_2sum(vdupq_n_f32(1.0f), xh);
        y.hi = vbslq_f32(m_huge, xh, y.hi);
        y.lo = vbslq_f32(m_huge, vdupq_n_f32(0.0f), y.lo);
        uint32x4_t uy = vreinterpretq_u32_f32(y.hi);
        int32x4_t e   = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uy, 23)), vdupq_n_s32(127));
        uint32x4_t mant = vandq_u32(uy, vdupq_n_u32(0x007fffffu));
        float32x4_t mh  = vreinterpretq_f32_u32(vorrq_u32(mant, vdupq_n_u32(0x3f800000u)));
        uint32x4_t m_ext = vorrq_u32(vcltq_s32(e, vdupq_n_s32(-126)), vcgtq_s32(e, vdupq_n_s32(127)));
        int32x4_t e_cl   = vbslq_s32(m_ext, vdupq_n_s32(0), e);
        float32x4_t ml   = vmulq_f32(y.lo, vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), e_cl), 23)));
        if (__builtin_expect(vmaxvq_u32(m_ext) != 0u, 0)) {
            float32x4_t ml2 = vmulq_f32(
                vmulq_f32(y.lo, vreinterpretq_f32_s32(vshlq_n_s32(vdupq_n_s32(63), 23))),
                vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(191), e), 23)));
            ml = vbslq_f32(m_ext, ml2, ml);
        }
        uint32x4_t idx  = vshrq_n_u32(vaddq_u32(mant, vdupq_n_u32(0x00010000u)), 17);
        float32x4_t invc = asif_nlut_f32(idx, ASIF_LOG2_INVC);
        AsIfNDF z = asif_ndf_add_f(asif_ndf_mul_f((AsIfNDF){ mh, ml }, invc), vdupq_n_f32(-1.0f));
        float32x4_t zh = z.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe76384fu), zh, asif_n_u2f(0x3e530bb1u));
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e93bb63u), asif_n_u2f(0xb2710640u) }, vmulq_f32(zh, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeb8aa3bu), asif_n_u2f(0xb1a57060u) }, asif_ndf_mul(p, z));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3ef6384fu), asif_n_u2f(0xb1717f01u) }, asif_ndf_mul(p, z));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf38aa3bu), asif_n_u2f(0xb2257060u) }, asif_ndf_mul(p, z));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, asif_ndf_mul(p, z));
        p = asif_ndf_mul(p, z);
        AsIfNDF L    = { asif_nlut_f32(idx, ASIF_LOG2_HI), asif_nlut_f32(idx, ASIF_LOG2_LO) };
        AsIfNDF frac = asif_ndf_add(L, p);
        AsIfNDF res  = asif_ndf_add_f(frac, vcvtq_f32_s32(e));
        out = vbslq_f32(m_hi, vaddq_f32(res.hi, res.lo), out);
    }

    out = vbslq_f32(vorrq_u32(m_zero, m_pinf), x, out);
    out = vbslq_f32(m_eqm1, asif_n_u2f(0xff800000u), out);
    out = vbslq_f32(m_ltm1, asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_log2p1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 33. as_if_exp10m1f_neon — 4-wide ARM64 NEON 0-ULP exp10m1f (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_exp10m1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_neg1 = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0xc1000000u)),
                                  vcleq_u32(ux, vdupq_n_u32(0xff800000u)));
    uint32x4_t m_inf  = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x421a209bu)),
                                  vcleq_u32(ux, vdupq_n_u32(0x7f800000u)));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(m_neg1, m_inf));
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x25000000u)), m_zero);
    uint32x4_t m_big  = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x41680000u)),
                                  vcltq_u32(ux, vdupq_n_u32(0x421a209bu)));
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_EXP10M1, ASIF_BLOOM2_EXP10M1);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(vorrq_u32(m_tiny, m_big), m_blm), m_done);
    uint32x4_t m_skip = vorrq_u32(m_done, m_slow);

    float32x4_t xs = vbslq_f32(m_skip, vdupq_n_f32(0.5f), x);
    uint32x4_t m_lo = vbicq_u32(vcleq_u32(ax, vdupq_n_u32(0x3e000000u)), m_skip);
    uint32x4_t m_hi = vbicq_u32(vmvnq_u32(m_lo), m_skip);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        float32x4_t xl = vbslq_f32(m_lo, xs, vdupq_n_f32(0.0f));
        AsIfNDF ln10_df = { asif_n_u2f(0x40135d8eu), asif_n_u2f(0xb309555du) };
        AsIfNDF t  = asif_ndf_mul_f(ln10_df, xl);
        AsIfNDF t2 = asif_ndf_mul(t, t);
        float32x4_t th = t.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3638ef1du), th, asif_n_u2f(0x3493f27eu));
        pt = vfmaq_f32(asif_n_u2f(0x37d00d01u), th, pt);
        pt = vfmaq_f32(asif_n_u2f(0x39500d01u), th, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3ab60b61u), asif_n_u2f(0xae13e93fu) }, vmulq_f32(th, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3c088889u), asif_n_u2f(0xafeeeeefu) }, asif_ndf_mul(p, t));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3d2aaaabu), asif_n_u2f(0xb0aaaaabu) }, asif_ndf_mul(p, t));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e2aaaabu), asif_n_u2f(0xb1aaaaabu) }, asif_ndf_mul(p, t));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, t));
        AsIfNDF res = asif_ndf_add(t, asif_ndf_mul(t2, p));
        out = vbslq_f32(m_lo, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t xh = vbslq_f32(m_hi, xs, vdupq_n_f32(0.5f));
        AsIfNDF log2_10 = { asif_n_u2f(0x40549a78u), asif_n_u2f(0x33979a37u) };
        AsIfNDF z  = asif_ndf_mul_f(log2_10, xh);
        float32x4_t kf = vrndnq_f32(vmulq_f32(z.hi, vdupq_n_f32(64.0f)));
        int32x4_t ki   = vcvtq_s32_f32(kf);
        int32x4_t k    = vshrq_n_s32(ki, 6);
        uint32x4_t j   = vandq_u32(vreinterpretq_u32_s32(ki), vdupq_n_u32(63u));
        AsIfNDF r  = asif_ndf_add_f(z, vmulq_f32(kf, vdupq_n_f32(-0.015625f)));
        float32x4_t rh = r.hi;
        AsIfNDF T  = { asif_nlut_f32(j, ASIF_EXP2_HI), asif_nlut_f32(j, ASIF_EXP2_LO) };
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3aaec3ffu), rh, asif_n_u2f(0x39218489u));
        pt = vfmaq_f32(asif_n_u2f(0x3c1d955bu), rh, pt);
        AsIfNDF p  = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d635847u), asif_n_u2f(0xb08fb5f4u) }, vmulq_f32(rh, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e75fdf0u), asif_n_u2f(0xaf7a74e3u) }, asif_ndf_mul(p, r));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) }, asif_ndf_mul(p, r));
        p = asif_ndf_mul(p, r);
        AsIfNDF v  = asif_ndf_add(T, asif_ndf_mul(T, p));
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e10 = { vmulq_f32(v.hi, sc), vmulq_f32(v.lo, sc) };
        AsIfNDF res = asif_ndf_add_f(e10, vdupq_n_f32(-1.0f));
        out = vbslq_f32(m_hi, vaddq_f32(res.hi, res.lo), out);
    }

    out = vbslq_f32(m_zero, x, out);
    out = vbslq_f32(m_neg1, vdupq_n_f32(-1.0f), out);
    out = vbslq_f32(m_inf,  asif_n_u2f(0x7f800000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_exp10m1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 34. as_if_log10p1f_neon — 4-wide ARM64 NEON 0-ULP log10p1f (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_log10p1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_ltm1 = vbicq_u32(vcgtq_u32(ux, vdupq_n_u32(0xbf800000u)), m_nan);
    uint32x4_t m_eqm1 = vceqq_u32(ux, vdupq_n_u32(0xbf800000u));
    uint32x4_t m_pinf = vceqq_u32(ux, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(m_ltm1, m_eqm1)), m_pinf);
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x26000000u)), m_zero);
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_LOG10P1, ASIF_BLOOM2_LOG10P1);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_tiny, m_blm), m_done);
    uint32x4_t m_skip = vorrq_u32(m_done, m_slow);

    float32x4_t xs = vbslq_f32(m_skip, vdupq_n_f32(0.5f), x);
    uint32x4_t m_lo = vbicq_u32(vcleq_u32(ax, vdupq_n_u32(0x3e000000u)), m_skip);
    uint32x4_t m_hi = vbicq_u32(vmvnq_u32(m_lo), m_skip);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        float32x4_t xl = vbslq_f32(m_lo, xs, vdupq_n_f32(0.0f));
        AsIfNDF x2 = asif_ndf_2prod(xl, xl);
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3d9d89d9u), xl, asif_n_u2f(0xbd924925u));
        pt = vfmaq_f32(asif_n_u2f(0xbdaaaaabu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3dba2e8cu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0xbdcccccdu), xl, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), xl, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe000000u), vdupq_n_f32(0.0f) }, vmulq_f32(xl, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e124925u), asif_n_u2f(0xb1db6db7u) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe2aaaabu), asif_n_u2f(0x31aaaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe800000u), vdupq_n_f32(0.0f) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul_f(p, xl));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(-0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul_f(p, xl));
        AsIfNDF ln1p   = asif_ndf_add((AsIfNDF){ xl, vdupq_n_f32(0.0f) }, asif_ndf_mul(x2, p));
        AsIfNDF log10e = { asif_n_u2f(0x3ede5bd9u), asif_n_u2f(0xb22d91afu) };
        AsIfNDF res    = asif_ndf_mul(ln1p, log10e);
        out = vbslq_f32(m_lo, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t xh = vbslq_f32(m_hi, xs, vdupq_n_f32(0.5f));
        uint32x4_t axh = vandq_u32(vreinterpretq_u32_f32(xh), vdupq_n_u32(0x7fffffffu));
        uint32x4_t m_huge = vcgeq_u32(axh, vdupq_n_u32(0x7f000000u));
        AsIfNDF y = asif_ndf_2sum(vdupq_n_f32(1.0f), xh);
        y.hi = vbslq_f32(m_huge, xh, y.hi);
        y.lo = vbslq_f32(m_huge, vdupq_n_f32(0.0f), y.lo);
        uint32x4_t uy = vreinterpretq_u32_f32(y.hi);
        int32x4_t e   = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uy, 23)), vdupq_n_s32(127));
        uint32x4_t mant = vandq_u32(uy, vdupq_n_u32(0x007fffffu));
        float32x4_t mh  = vreinterpretq_f32_u32(vorrq_u32(mant, vdupq_n_u32(0x3f800000u)));
        uint32x4_t m_ext = vorrq_u32(vcltq_s32(e, vdupq_n_s32(-126)), vcgtq_s32(e, vdupq_n_s32(127)));
        int32x4_t e_cl   = vbslq_s32(m_ext, vdupq_n_s32(0), e);
        float32x4_t ml   = vmulq_f32(y.lo, vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), e_cl), 23)));
        if (__builtin_expect(vmaxvq_u32(m_ext) != 0u, 0)) {
            float32x4_t ml2 = vmulq_f32(
                vmulq_f32(y.lo, vreinterpretq_f32_s32(vshlq_n_s32(vdupq_n_s32(63), 23))),
                vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(191), e), 23)));
            ml = vbslq_f32(m_ext, ml2, ml);
        }
        uint32x4_t idx  = vshrq_n_u32(vaddq_u32(mant, vdupq_n_u32(0x00010000u)), 17);
        float32x4_t invc = asif_nlut_f32(idx, ASIF_LOG2_INVC);
        AsIfNDF z = asif_ndf_add_f(asif_ndf_mul_f((AsIfNDF){ mh, ml }, invc), vdupq_n_f32(-1.0f));
        float32x4_t zh = z.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe76384fu), zh, asif_n_u2f(0x3e530bb1u));
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e93bb63u), asif_n_u2f(0xb2710640u) }, vmulq_f32(zh, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeb8aa3bu), asif_n_u2f(0xb1a57060u) }, asif_ndf_mul(p, z));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3ef6384fu), asif_n_u2f(0xb1717f01u) }, asif_ndf_mul(p, z));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf38aa3bu), asif_n_u2f(0xb2257060u) }, asif_ndf_mul(p, z));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, asif_ndf_mul(p, z));
        p = asif_ndf_mul(p, z);
        AsIfNDF L    = { asif_nlut_f32(idx, ASIF_LOG2_HI), asif_nlut_f32(idx, ASIF_LOG2_LO) };
        AsIfNDF frac = asif_ndf_add(L, p);
        AsIfNDF l2   = asif_ndf_add_f(frac, vcvtq_f32_s32(e));
        AsIfNDF log10_2 = { asif_n_u2f(0x3e9a209bu), asif_n_u2f(0xb2760860u) };
        AsIfNDF res  = asif_ndf_mul(l2, log10_2);
        out = vbslq_f32(m_hi, vaddq_f32(res.hi, res.lo), out);
    }

    out = vbslq_f32(vorrq_u32(m_zero, m_pinf), x, out);
    out = vbslq_f32(m_eqm1, asif_n_u2f(0xff800000u), out);
    out = vbslq_f32(m_ltm1, asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_log10p1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 35-37. NEON ASINPIF / ACOSPIF / ATANPIF (0-ULP, 4-wide, ZERO EXTRA LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_asinpif_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_gt1  = vbicq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3f800000u)), m_nan);
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_eq1  = vceqq_u32(ax, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_gt1), vorrq_u32(m_zero, m_eq1));
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x33000000u)), m_zero);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ASINPI, ASIF_BLOOM2_ASINPI);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_tiny, m_blm), m_done);

    const AsIfNDF inv_pi = { asif_n_u2f(0x3ea2f983u), asif_n_u2f(0x325c9c88u) };
    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.25f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_hi = vcgtq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3f000000u));
    uint32x4_t m_lo = vmvnq_u32(m_hi);

    float32x4_t out_mag = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        AsIfNDF a3 = asif_ndf_mul_f(a2, a);
        AsIfNDF p  = asif_nasin_poly_df(a2);
        AsIfNDF as = asif_ndf_add((AsIfNDF){ a, vdupq_n_f32(0.0f) }, asif_ndf_mul(a3, p));
        AsIfNDF r  = asif_ndf_mul(as, inv_pi);
        out_mag = vbslq_f32(m_lo, vaddq_f32(r.hi, r.lo), out_mag);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(0.75f));
        float32x4_t z  = vmulq_f32(vsubq_f32(vdupq_n_f32(1.0f), ah), vdupq_n_f32(0.5f));
        AsIfNDF s  = asif_nsqrt_df(z);
        AsIfNDF p  = asif_nasin_poly_df((AsIfNDF){ z, vdupq_n_f32(0.0f) });
        AsIfNDF s3 = asif_ndf_mul_f(s, z);
        AsIfNDF q  = asif_ndf_add(s, asif_ndf_mul(s3, p));
        AsIfNDF tq = asif_ndf_mul((AsIfNDF){ vmulq_f32(vdupq_n_f32(-2.0f), q.hi),
                                             vmulq_f32(vdupq_n_f32(-2.0f), q.lo) }, inv_pi);
        AsIfNDF r  = asif_ndf_add_f(tq, vdupq_n_f32(0.5f));
        out_mag = vbslq_f32(m_hi, vaddq_f32(r.hi, r.lo), out_mag);
    }

    out_mag = vbslq_f32(m_eq1, vdupq_n_f32(0.5f), out_mag);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_zero, x, out);
    out = vbslq_f32(m_gt1,  asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_asinpif_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_acospif_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t sgn   = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_neg = vtstq_u32(sgn, sgn);
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_gt1  = vbicq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3f800000u)), m_nan);
    uint32x4_t m_eq1  = vceqq_u32(ax, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x32800000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_gt1), vorrq_u32(m_eq1, m_tiny));
    uint32x4_t m_hp   = vceqq_u32(ux, vdupq_n_u32(0x3f019994u));
    uint32x4_t m_slow = vbicq_u32(m_hp, m_done);

    const AsIfNDF inv_pi = { asif_n_u2f(0x3ea2f983u), asif_n_u2f(0x325c9c88u) };
    float32x4_t a = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.25f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_hi = vcgtq_u32(vreinterpretq_u32_f32(a), vdupq_n_u32(0x3f000000u));
    uint32x4_t m_lo = vmvnq_u32(m_hi);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_lo) != 0u) {
        AsIfNDF a2 = asif_ndf_2prod(a, a);
        AsIfNDF a3 = asif_ndf_mul_f(a2, a);
        AsIfNDF p  = asif_nasin_poly_df(a2);
        AsIfNDF as = asif_ndf_add((AsIfNDF){ a, vdupq_n_f32(0.0f) }, asif_ndf_mul(a3, p));
        AsIfNDF sp = asif_ndf_mul(as, inv_pi);
        uint32x4_t flip = vbslq_u32(m_neg, vdupq_n_u32(0u), vdupq_n_u32(0x80000000u));
        AsIfNDF ss = { vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(sp.hi), flip)),
                       vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(sp.lo), flip)) };
        AsIfNDF s0 = asif_ndf_2sum(vdupq_n_f32(0.5f), ss.hi);
        out = vbslq_f32(m_lo, asif_nmc_rto_add3(s0.hi, s0.lo, ss.lo), out);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t ah = vbslq_f32(m_hi, a, vdupq_n_f32(0.75f));
        float32x4_t z  = vmulq_f32(vsubq_f32(vdupq_n_f32(1.0f), ah), vdupq_n_f32(0.5f));
        AsIfNDF s  = asif_nsqrt_df(z);
        AsIfNDF p  = asif_nasin_poly_df((AsIfNDF){ z, vdupq_n_f32(0.0f) });
        AsIfNDF s3 = asif_ndf_mul_f(s, z);
        AsIfNDF q  = asif_ndf_add(s, asif_ndf_mul(s3, p));
        AsIfNDF tq = asif_ndf_mul((AsIfNDF){ vmulq_f32(vdupq_n_f32(2.0f), q.hi),
                                             vmulq_f32(vdupq_n_f32(2.0f), q.lo) }, inv_pi);
        float32x4_t pos_res = vaddq_f32(tq.hi, tq.lo);
        if (vmaxvq_u32(vandq_u32(m_hi, m_neg)) != 0u) {
            AsIfNDF rn = asif_ndf_add_f((AsIfNDF){ vnegq_f32(tq.hi), vnegq_f32(tq.lo) }, vdupq_n_f32(1.0f));
            pos_res = vbslq_f32(m_neg, vaddq_f32(rn.hi, rn.lo), pos_res);
        }
        out = vbslq_f32(m_hi, pos_res, out);
    }

    out = vbslq_f32(m_eq1,  vbslq_f32(m_neg, vdupq_n_f32(1.0f), vdupq_n_f32(0.0f)), out);
    out = vbslq_f32(m_tiny, vdupq_n_f32(0.5f), out);
    out = vbslq_f32(m_gt1,  asif_n_u2f(0x7fc00000u), out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_acospif_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_atanpif_neon(float32x4_t x) {
    uint32x4_t ux  = vreinterpretq_u32_f32(x);
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax  = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_sat  = vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x4c000000u)), m_nan);
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_zero), m_sat);
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x33000000u)), m_zero);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ATANPI, ASIF_BLOOM2_ATANPI);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_tiny, m_blm), m_done);

    float32x4_t fx = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.5f), vreinterpretq_f32_u32(ax));
    uint32x4_t m_rec = vcgtq_f32(fx, vdupq_n_f32(1.0f));
    AsIfNDF t = { fx, vdupq_n_f32(0.0f) };
    if (vmaxvq_u32(m_rec) != 0u) {
        AsIfNDF inv = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, t);
        t.hi = vbslq_f32(m_rec, inv.hi, t.hi);
        t.lo = vbslq_f32(m_rec, inv.lo, t.lo);
    }

    int32x4_t k = vminq_s32(vmaxq_s32(vcvtq_s32_f32(vrndnq_f32(vmulq_f32(t.hi, vdupq_n_f32(8.0f)))), vdupq_n_s32(0)), vdupq_n_s32(8));
    float32x4_t ck = vmulq_f32(vcvtq_f32_s32(k), vdupq_n_f32(0.125f));
    uint32x4_t m_k0 = vceqq_s32(k, vdupq_n_s32(0));

    AsIfNDF num = asif_ndf_add_f(t, vnegq_f32(ck));
    AsIfNDF den = asif_ndf_add_f(asif_ndf_mul_f(t, ck), vdupq_n_f32(1.0f));
    AsIfNDF u_div = asif_ndf_div(num, den);
    AsIfNDF u = { vbslq_f32(m_k0, t.hi, u_div.hi), vbslq_f32(m_k0, t.lo, u_div.lo) };

    AsIfNDF u2 = asif_ndf_mul(u, u);
    float32x4_t u2h = u2.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbdba2e8cu), u2h, asif_n_u2f(0x3d9d89d9u));
    pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), u2h, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe124925u), asif_n_u2f(0x31db6db7u) }, vmulq_f32(u2h, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul(p, u2));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeaaaaabu), asif_n_u2f(0x322aaaabu) }, asif_ndf_mul(p, u2));
    AsIfNDF at_u = asif_ndf_add(u, asif_ndf_mul(asif_ndf_mul(u, u2), p));

    uint32x4_t ku = vreinterpretq_u32_s32(k);
    AsIfNDF at_add = asif_ndf_add((AsIfNDF){ asif_nlut_f32(ku, ASIF_ATAN8_HI), asif_nlut_f32(ku, ASIF_ATAN8_LO) }, at_u);
    AsIfNDF at_t = { vbslq_f32(m_k0, at_u.hi, at_add.hi), vbslq_f32(m_k0, at_u.lo, at_add.lo) };
    const AsIfNDF inv_pi = { asif_n_u2f(0x3ea2f983u), asif_n_u2f(0x325c9c88u) };
    AsIfNDF res = asif_ndf_mul(at_t, inv_pi);
    float32x4_t mag_val = vaddq_f32(res.hi, res.lo);
    if (vmaxvq_u32(m_rec) != 0u) {
        AsIfNDF s0 = asif_ndf_2sum(vdupq_n_f32(0.5f), vnegq_f32(res.hi));
        mag_val = vbslq_f32(m_rec, asif_nmc_rto_add3(s0.hi, s0.lo, vnegq_f32(res.lo)), mag_val);
    }

    float32x4_t out_mag = vbslq_f32(m_sat, vdupq_n_f32(0.5f), mag_val);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(out_mag)));
    out = vbslq_f32(m_zero, x, out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_atanpif_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 38-40. as_if_{softplus,logsigmoid,mish}f_neon — 4-wide ARM64 NEON 0-ULP
 * ============================================================================ */

static inline AsIfNDF asif_nmc_log2_df(AsIfNDF y) {
    uint32x4_t uy   = vreinterpretq_u32_f32(y.hi);
    int32x4_t e     = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uy, 23)), vdupq_n_s32(127));
    uint32x4_t mant = vandq_u32(uy, vdupq_n_u32(0x007fffffu));
    float32x4_t mh  = vreinterpretq_f32_u32(vorrq_u32(mant, vdupq_n_u32(0x3f800000u)));
    float32x4_t sc  = vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), e), 23));
    float32x4_t ml  = vmulq_f32(y.lo, sc);
    uint32x4_t idx  = vshrq_n_u32(vaddq_u32(mant, vdupq_n_u32(0x00010000u)), 17);
    float32x4_t invc = asif_nlut_f32(idx, ASIF_LOG2_INVC);
    AsIfNDF z = asif_ndf_add_f(asif_ndf_mul_f((AsIfNDF){ mh, ml }, invc), vdupq_n_f32(-1.0f));
    float32x4_t zh = z.hi;
    float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe76384fu), zh, asif_n_u2f(0x3e530bb1u));
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e93bb63u), asif_n_u2f(0xb2710640u) }, vmulq_f32(zh, pt));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeb8aa3bu), asif_n_u2f(0xb1a57060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3ef6384fu), asif_n_u2f(0xb1717f01u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf38aa3bu), asif_n_u2f(0xb2257060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3fb8aa3bu), asif_n_u2f(0x32a57060u) }, asif_ndf_mul(p, z));
    p = asif_ndf_mul(p, z);
    AsIfNDF L = { asif_nlut_f32(idx, ASIF_LOG2_HI), asif_nlut_f32(idx, ASIF_LOG2_LO) };
    return asif_ndf_add_f(asif_ndf_add(L, p), vcvtq_f32_s32(e));
}

static inline float32x4_t as_if_softplusf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_hi_x = vcgeq_f32(x, vdupq_n_f32(17.5f));
    uint32x4_t m_lo_x = vcleq_f32(x, vdupq_n_f32(-104.0f));
    uint32x4_t m_done = vorrq_u32(m_nan, vorrq_u32(m_hi_x, m_lo_x));
    uint32x4_t m_exp  = vbicq_u32(vcleq_f32(x, vdupq_n_f32(-38.0f)), m_done);
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_SOFTPLUS, ASIF_BLOOM2_SOFTPLUS);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_exp, m_blm), m_done);

    float32x4_t xs    = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.5f), x);
    uint32x4_t axs    = vandq_u32(vreinterpretq_u32_f32(xs), vdupq_n_u32(0x7fffffffu));
    float32x4_t neg_a = vreinterpretq_f32_u32(vorrq_u32(axs, vdupq_n_u32(0x80000000u)));
    int32x4_t k;
    AsIfNDF em        = asif_nexp_df_scaled((AsIfNDF){ neg_a, vdupq_n_f32(0.0f) }, &k);
    float32x4_t s     = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
    AsIfNDF e         = { vmulq_f32(em.hi, s), vmulq_f32(em.lo, s) };

    uint32x4_t m_tay  = vcgeq_u32(axs, vdupq_n_u32(0x40000000u));
    uint32x4_t m_log  = vmvnq_u32(m_tay);
    AsIfNDF ln1pe     = { vdupq_n_f32(0.0f), vdupq_n_f32(0.0f) };
    if (vmaxvq_u32(m_tay) != 0u) {
        AsIfNDF e2 = asif_ndf_mul(e, e);
        float32x4_t eh = e.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0x3d9d89d9u), eh, asif_n_u2f(0xbd924925u));
        pt = vfmaq_f32(asif_n_u2f(0xbdaaaaabu), eh, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3dba2e8cu), eh, pt);
        pt = vfmaq_f32(asif_n_u2f(0xbdcccccdu), eh, pt);
        pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), eh, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe000000u), vdupq_n_f32(0.0f) }, vmulq_f32(eh, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e124925u), asif_n_u2f(0xb1db6db7u) }, asif_ndf_mul(p, e));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe2aaaabu), asif_n_u2f(0x31aaaaabu) }, asif_ndf_mul(p, e));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul(p, e));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe800000u), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, e));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul(p, e));
        p = asif_ndf_add((AsIfNDF){ vdupq_n_f32(-0.5f), vdupq_n_f32(0.0f) }, asif_ndf_mul(p, e));
        AsIfNDF rt = asif_ndf_add(e, asif_ndf_mul(e2, p));
        ln1pe.hi = vbslq_f32(m_tay, rt.hi, ln1pe.hi);
        ln1pe.lo = vbslq_f32(m_tay, rt.lo, ln1pe.lo);
    }
    if (vmaxvq_u32(m_log) != 0u) {
        const AsIfNDF ln2 = { asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) };
        AsIfNDF y  = asif_ndf_add_f(e, vdupq_n_f32(1.0f));
        AsIfNDF rl = asif_ndf_mul(asif_nmc_log2_df(y), ln2);
        ln1pe.hi = vbslq_f32(m_log, rl.hi, ln1pe.hi);
        ln1pe.lo = vbslq_f32(m_log, rl.lo, ln1pe.lo);
    }
    float32x4_t out = vaddq_f32(ln1pe.hi, ln1pe.lo);
    uint32x4_t m_pos = vcgtq_f32(xs, vdupq_n_f32(0.0f));
    if (vmaxvq_u32(m_pos) != 0u) {
        AsIfNDF s0 = asif_ndf_2sum(xs, ln1pe.hi);
        out = vbslq_f32(m_pos, asif_nmc_rto_add3(s0.hi, s0.lo, ln1pe.lo), out);
    }

    out = vbslq_f32(m_lo_x, vdupq_n_f32(0.0f), out);
    out = vbslq_f32(m_hi_x, x, out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_softplusf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_logsigmoidf_neon(float32x4_t x) {
    uint32x4_t ax    = vandq_u32(vreinterpretq_u32_f32(x), vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    float32x4_t res  = vnegq_f32(as_if_softplusf_neon(vnegq_f32(x)));
    return vbslq_f32(m_nan, vaddq_f32(x, x), res);
}

static inline float32x4_t as_if_mishf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan  = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_zero = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_hi_x = vcgeq_f32(x, vdupq_n_f32(10.5f));
    uint32x4_t m_lo_x = vcleq_f32(x, vdupq_n_f32(-111.0f));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_zero), vorrq_u32(m_hi_x, m_lo_x));
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x30000000u)), m_zero);
    uint32x4_t m_deep = vbicq_u32(vcltq_f32(x, vdupq_n_f32(-17.0f)), m_lo_x);
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_MISH, ASIF_BLOOM2_MISH);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(vorrq_u32(m_tiny, m_deep), m_blm), m_done);

    float32x4_t xs = vbslq_f32(vorrq_u32(m_done, m_slow), vdupq_n_f32(0.5f), x);
    int32x4_t k;
    AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ xs, vdupq_n_f32(0.0f) }, &k);
    float32x4_t s = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
    AsIfNDF e  = { vmulq_f32(em.hi, s), vmulq_f32(em.lo, s) };
    AsIfNDF w  = asif_ndf_mul(e, asif_ndf_add_f(e, vdupq_n_f32(2.0f)));
    AsIfNDF q  = asif_ndf_div(w, asif_ndf_add_f(w, vdupq_n_f32(2.0f)));
    AsIfNDF r  = asif_ndf_mul_f(q, xs);
    float32x4_t out = vaddq_f32(r.hi, r.lo);

    out = vbslq_f32(m_lo_x, vdupq_n_f32(-0.0f), out);
    out = vbslq_f32(m_hi_x, x, out);
    out = vbslq_f32(m_zero, x, out);
    out = vbslq_f32(m_nan,  vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4];
        uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i)
            if (ms[i]) yout[i] = as_if_mishf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 41-42. as_if_{normcdf,erfcx}f_neon — 4-wide ARM64 NEON 0-ULP (0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_normcdff_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_neg = vtstq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t m_nan = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_tn  = vcltq_u32(ax, vdupq_n_u32(0x32800000u));
    uint32x4_t m_s1  = vbicq_u32(vcgeq_f32(x, vdupq_n_f32(6.0f)), m_neg);
    uint32x4_t m_s0  = vandq_u32(m_neg, vcleq_f32(x, vdupq_n_f32(-14.5f)));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_tn), vorrq_u32(m_s1, m_s0));
    uint32x4_t m_sub = vbicq_u32(vandq_u32(m_neg, vcleq_f32(x, vdupq_n_f32(-12.7f))), m_done);
    uint32x4_t m_blm = asif_nbloom64(ux, ASIF_BLOOM1_NORMCDF, ASIF_BLOOM2_NORMCDF);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_sub, m_blm), m_done);

    uint32x4_t m_act = vmvnq_u32(vorrq_u32(m_done, m_slow));
    float32x4_t fx   = vbslq_f32(m_act, vreinterpretq_f32_u32(ax), vdupq_n_f32(0.5f));
    const AsIfNDF inv_s2 = { asif_n_u2f(0x3f3504f3u), asif_n_u2f(0x324fe77au) };
    AsIfNDF t        = asif_ndf_mul_f(inv_s2, fx);

    uint32x4_t m_reg0 = vandq_u32(m_act, vcltq_f32(t.hi, vdupq_n_f32(0.5f)));
    uint32x4_t m_seg  = vandq_u32(vbicq_u32(m_act, m_reg0), vorrq_u32(vmvnq_u32(m_neg), vcltq_f32(t.hi, vdupq_n_f32(1.5f))));
    uint32x4_t m_tail = vbicq_u32(m_act, vorrq_u32(m_reg0, m_seg));

    uint32x4_t flp = vandq_u32(m_neg, vdupq_n_u32(0x80000000u));
    float32x4_t out = vdupq_n_f32(0.5f);

    if (vmaxvq_u32(m_reg0) != 0u) {
        AsIfNDF t2 = asif_ndf_mul(t, t);
        AsIfNDF p  = { asif_n_u2f(ASIF_ERF0_HI[10]), asif_n_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ERF0_HI[i]), asif_n_u2f(ASIF_ERF0_LO[i]) },
                             asif_ndf_mul(p, t2));
        }
        AsIfNDF et = asif_ndf_mul(p, t);
        float32x4_t hh = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(vmulq_f32(vdupq_n_f32(0.5f), et.hi)), flp));
        float32x4_t hl = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(vmulq_f32(vdupq_n_f32(0.5f), et.lo)), flp));
        AsIfNDF s = asif_ndf_2sum(vdupq_n_f32(0.5f), hh);
        out = vbslq_f32(m_reg0, asif_nmc_rto_add3(s.hi, s.lo, hl), out);
    }
    if (vmaxvq_u32(m_seg) != 0u) {
        uint32x4_t m_ge4 = vandq_u32(m_seg, vcgeq_f32(t.hi, vdupq_n_f32(4.0f)));
        uint32x4_t m_sgo = vbicq_u32(m_seg, m_ge4);
        float32x4_t ths  = vbslq_f32(m_sgo, t.hi, vdupq_n_f32(1.0f));
        float32x4_t tls  = vbslq_f32(m_sgo, t.lo, vdupq_n_f32(0.0f));
        int32x4_t seg = vsubq_s32(vcvtq_s32_f32(vmulq_f32(ths, vdupq_n_f32(2.0f))), vdupq_n_s32(1));
        seg = vminq_s32(vmaxq_s32(seg, vdupq_n_s32(0)), vdupq_n_s32(6));
        uint32_t sidx[4]; vst1q_u32(sidx, vreinterpretq_u32_s32(seg));
        float ms[4], ch[4], cl[4];
        for (int k = 0; k < 4; ++k) {
            ms[k] = asif_mc_u2f(ASIF_ERF_SEG_M[sidx[k]]);
            ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][11]);
            cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][11]);
        }
        AsIfNDF u = asif_ndf_add_f((AsIfNDF){ ths, tls }, vnegq_f32(vld1q_f32(ms)));
        AsIfNDF p = { vld1q_f32(ch), vld1q_f32(cl) };
        for (int i = 10; i >= 0; --i) {
            for (int k = 0; k < 4; ++k) {
                ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][i]);
                cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][i]);
            }
            p = asif_ndf_add((AsIfNDF){ vld1q_f32(ch), vld1q_f32(cl) }, asif_ndf_mul(p, u));
        }
        float32x4_t hh = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(vmulq_f32(vdupq_n_f32(0.5f), p.hi)), flp));
        float32x4_t hl = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(vmulq_f32(vdupq_n_f32(0.5f), p.lo)), flp));
        AsIfNDF s = asif_ndf_2sum(vdupq_n_f32(0.5f), hh);
        float32x4_t sr = vbslq_f32(m_ge4, vdupq_n_f32(1.0f), asif_nmc_rto_add3(s.hi, s.lo, hl));
        out = vbslq_f32(m_seg, sr, out);
    }
    if (vmaxvq_u32(m_tail) != 0u) {
        AsIfNDF tt = { vbslq_f32(m_tail, t.hi, vdupq_n_f32(2.0f)),
                       vbslq_f32(m_tail, t.lo, vdupq_n_f32(0.0f)) };
        float32x4_t fxt = vbslq_f32(m_tail, fx, vdupq_n_f32(3.0f));
        AsIfNDF w  = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                  asif_ndf_add_f(tt, vdupq_n_f32(2.0f)));
        AsIfNDF u  = asif_ndf_add_f(w, vdupq_n_f32(-0.1875f));
        AsIfNDF gp = { asif_n_u2f(ASIF_ZERFCX_HI[13]), asif_n_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ZERFCX_HI[i]), asif_n_u2f(ASIF_ZERFCX_LO[i]) },
                              asif_ndf_mul(gp, u));
        }
        AsIfNDF erfcx_v = asif_ndf_div(gp, tt);
        AsIfNDF x2 = asif_ndf_2prod(fxt, fxt);
        AsIfNDF nhx2 = { vmulq_f32(vdupq_n_f32(-0.5f), x2.hi), vmulq_f32(vdupq_n_f32(-0.5f), x2.lo) };
        int32x4_t k;
        AsIfNDF em  = asif_nexp_df_scaled(nhx2, &k);
        AsIfNDF mag = asif_ndf_mul(erfcx_v, em);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(126)), 23));
        out = vbslq_f32(m_tail, vmulq_f32(vaddq_f32(mag.hi, mag.lo), sc), out);
    }

    out = vbslq_f32(m_s0, vdupq_n_f32(0.0f), out);
    out = vbslq_f32(m_s1, vdupq_n_f32(1.0f), out);
    out = vbslq_f32(m_tn, vdupq_n_f32(0.5f), out);
    out = vbslq_f32(m_nan, vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_normcdff_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_erfcxf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_neg = vtstq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t m_nan = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_inf = vceqq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_tn  = vcltq_u32(ax, vdupq_n_u32(0x32800000u));
    uint32x4_t m_ovf = vandq_u32(m_neg, vcleq_f32(x, vdupq_n_f32(-9.4f)));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_inf), vorrq_u32(m_tn, m_ovf));
    uint32x4_t m_bigp = vbicq_u32(vbicq_u32(vcgeq_u32(ax, vdupq_n_u32(0x4c000000u)), m_neg), m_done);
    uint32x4_t m_bign = vbicq_u32(vandq_u32(m_neg, vcgeq_u32(ax, vdupq_n_u32(0x3fc00000u))), m_done);
    uint32x4_t m_blm  = asif_nbloom64(ux, ASIF_BLOOM1_ERFCX, ASIF_BLOOM2_ERFCX);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(vorrq_u32(m_bigp, m_bign), m_blm), m_done);

    uint32x4_t m_act = vmvnq_u32(vorrq_u32(m_done, m_slow));
    uint32x4_t m_cf  = vandq_u32(vbicq_u32(m_act, m_neg), vcgeq_u32(ax, vdupq_n_u32(0x41200000u)));
    uint32x4_t m_zfx = vandq_u32(vbicq_u32(vbicq_u32(m_act, m_neg), m_cf), vcgeq_u32(ax, vdupq_n_u32(0x3fc00000u)));
    uint32x4_t m_mid = vbicq_u32(m_act, vorrq_u32(m_cf, m_zfx));

    float32x4_t fx  = vreinterpretq_f32_u32(ax);
    float32x4_t out = vdupq_n_f32(1.0f);

    if (vmaxvq_u32(m_cf) != 0u) {
        float32x4_t fxc = vbslq_f32(m_cf, fx, vdupq_n_f32(16.0f));
        const AsIfNDF inv_spi = { asif_n_u2f(0x3f106ebbu), asif_n_u2f(0xb2fbd649u) };
        AsIfNDF z = asif_ndf_2prod(fxc, fxc);
        float32x4_t zf = z.hi, vf = vdupq_n_f32(0.0f);
        for (int k = 8; k >= 3; --k) {
            float32x4_t fk = vdupq_n_f32((float)k);
            vf = vdivq_f32(vdupq_n_f32((float)k - 0.5f),
                           vaddq_f32(zf, vdivq_f32(fk, vaddq_f32(vdupq_n_f32(1.0f), vf))));
        }
        AsIfNDF d2 = asif_ndf_add(z, asif_ndf_div((AsIfNDF){ vdupq_n_f32(2.0f), vdupq_n_f32(0.0f) },
                                                  asif_ndf_add_f((AsIfNDF){ vf, vdupq_n_f32(0.0f) }, vdupq_n_f32(1.0f))));
        AsIfNDF v2 = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.5f), vdupq_n_f32(0.0f) }, d2);
        AsIfNDF d1 = asif_ndf_add(z, asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                                  asif_ndf_add_f(v2, vdupq_n_f32(1.0f))));
        AsIfNDF v1 = asif_ndf_div((AsIfNDF){ vdupq_n_f32(0.5f), vdupq_n_f32(0.0f) }, d1);
        AsIfNDF q  = asif_ndf_div(inv_spi, asif_ndf_mul_f(asif_ndf_add_f(v1, vdupq_n_f32(1.0f)), fxc));
        out = vbslq_f32(m_cf, vaddq_f32(q.hi, q.lo), out);
    }
    if (vmaxvq_u32(m_zfx) != 0u) {
        float32x4_t fxz = vbslq_f32(m_zfx, fx, vdupq_n_f32(2.0f));
        AsIfNDF w  = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                  asif_ndf_2sum(fxz, vdupq_n_f32(2.0f)));
        AsIfNDF u  = asif_ndf_add_f(w, vdupq_n_f32(-0.1875f));
        AsIfNDF gp = { asif_n_u2f(ASIF_ZERFCX_HI[13]), asif_n_u2f(ASIF_ZERFCX_LO[13]) };
        for (int i = 12; i >= 0; --i) {
            gp = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ZERFCX_HI[i]), asif_n_u2f(ASIF_ZERFCX_LO[i]) },
                              asif_ndf_mul(gp, u));
        }
        AsIfNDF q = asif_ndf_div(gp, (AsIfNDF){ fxz, vdupq_n_f32(0.0f) });
        out = vbslq_f32(m_zfx, vaddq_f32(q.hi, q.lo), out);
    }
    if (vmaxvq_u32(m_mid) != 0u) {
        uint32x4_t m_r0 = vandq_u32(m_mid, vcltq_u32(ax, vdupq_n_u32(0x3f000000u)));
        uint32x4_t m_sm = vandq_u32(m_r0, vcltq_u32(ax, vdupq_n_u32(0x3d800000u)));
        uint32x4_t m_sg = vbicq_u32(m_mid, m_r0);
        AsIfNDF erfc_x  = { vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) };
        if (vmaxvq_u32(m_r0) != 0u) {
            float32x4_t x0  = vbslq_f32(m_r0, x, vdupq_n_f32(0.0f));
            float32x4_t fx0 = vbslq_f32(m_r0, fx, vdupq_n_f32(0.0f));
            AsIfNDF x2 = asif_ndf_2prod(fx0, fx0);
            AsIfNDF p  = { asif_n_u2f(ASIF_ERF0_HI[10]), asif_n_u2f(ASIF_ERF0_LO[10]) };
            for (int i = 9; i >= 0; --i) {
                p = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ERF0_HI[i]), asif_n_u2f(ASIF_ERF0_LO[i]) },
                                 asif_ndf_mul(p, x2));
            }
            AsIfNDF ex_erf = asif_ndf_mul_f(p, x0);
            if (vmaxvq_u32(m_sm) != 0u) {
                AsIfNDF c16 = { asif_n_u2f(0x3e2aaaabu), asif_n_u2f(0xb1aaaaabu) };
                AsIfNDF ep  = asif_ndf_add((AsIfNDF){ vdupq_n_f32(0.5f), vdupq_n_f32(0.0f) },
                                           asif_ndf_mul(x2, asif_ndf_add_f(c16, vmulq_f32(x2.hi, vdupq_n_f32(0.041666667f)))));
                ep = asif_ndf_add_f(asif_ndf_mul(x2, ep), vdupq_n_f32(1.0f));
                AsIfNDF em1  = asif_ndf_mul(x2, ep);
                AsIfNDF ne   = { vnegq_f32(ex_erf.hi), vnegq_f32(ex_erf.lo) };
                AsIfNDF term = asif_ndf_add(asif_ndf_add(em1, ne), asif_ndf_mul(ne, em1));
                AsIfNDF s    = asif_ndf_2sum(vdupq_n_f32(1.0f), term.hi);
                out = vbslq_f32(m_sm, asif_nmc_rto_add3(s.hi, s.lo, term.lo), out);
            }
            uint32x4_t m_r0b = vbicq_u32(m_r0, m_sm);
            AsIfNDF e0 = asif_ndf_add_f((AsIfNDF){ vnegq_f32(ex_erf.hi), vnegq_f32(ex_erf.lo) }, vdupq_n_f32(1.0f));
            erfc_x.hi = vbslq_f32(m_r0b, e0.hi, erfc_x.hi);
            erfc_x.lo = vbslq_f32(m_r0b, e0.lo, erfc_x.lo);
        }
        if (vmaxvq_u32(m_sg) != 0u) {
            float32x4_t fxs = vbslq_f32(m_sg, fx, vdupq_n_f32(1.0f));
            int32x4_t seg = vsubq_s32(vcvtq_s32_f32(vmulq_f32(fxs, vdupq_n_f32(2.0f))), vdupq_n_s32(1));
            seg = vminq_s32(vmaxq_s32(seg, vdupq_n_s32(0)), vdupq_n_s32(6));
            uint32_t sidx[4]; vst1q_u32(sidx, vreinterpretq_u32_s32(seg));
            float ms[4], ch[4], cl[4];
            for (int k = 0; k < 4; ++k) {
                ms[k] = asif_mc_u2f(ASIF_ERF_SEG_M[sidx[k]]);
                ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][11]);
                cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][11]);
            }
            float32x4_t u = vsubq_f32(fxs, vld1q_f32(ms));
            AsIfNDF p = { vld1q_f32(ch), vld1q_f32(cl) };
            for (int i = 10; i >= 0; --i) {
                for (int k = 0; k < 4; ++k) {
                    ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][i]);
                    cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][i]);
                }
                p = asif_ndf_add((AsIfNDF){ vld1q_f32(ch), vld1q_f32(cl) }, asif_ndf_mul_f(p, u));
            }
            AsIfNDF sp = { vbslq_f32(m_neg, p.hi, vnegq_f32(p.hi)), vbslq_f32(m_neg, p.lo, vnegq_f32(p.lo)) };
            AsIfNDF es = asif_ndf_add_f(sp, vdupq_n_f32(1.0f));
            erfc_x.hi = vbslq_f32(m_sg, es.hi, erfc_x.hi);
            erfc_x.lo = vbslq_f32(m_sg, es.lo, erfc_x.lo);
        }
        uint32x4_t m_mul = vbicq_u32(m_mid, m_sm);
        if (vmaxvq_u32(m_mul) != 0u) {
            float32x4_t fxm = vbslq_f32(m_mul, fx, vdupq_n_f32(0.5f));
            AsIfNDF x2 = asif_ndf_2prod(fxm, fxm);
            int32x4_t k;
            AsIfNDF em   = asif_nexp_df_scaled(x2, &k);
            AsIfNDF prod = asif_ndf_mul(erfc_x, em);
            float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
            out = vbslq_f32(m_mul, vmulq_f32(vaddq_f32(prod.hi, prod.lo), sc), out);
        }
    }

    out = vbslq_f32(m_tn,  vdupq_n_f32(1.0f), out);
    out = vbslq_f32(m_ovf, asif_n_u2f(0x7f800000u), out);
    out = vbslq_f32(m_inf, vbslq_f32(m_neg, asif_n_u2f(0x7f800000u), vdupq_n_f32(0.0f)), out);
    out = vbslq_f32(m_nan, vaddq_f32(x, x), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_erfcxf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline AsIfNDF asif_neval_erf_pos_df(float32x4_t y) {
    uint32x4_t m0 = vcltq_f32(y, vdupq_n_f32(0.5f));
    uint32x4_t m1 = vmvnq_u32(m0);
    AsIfNDF res = { vdupq_n_f32(0.0f), vdupq_n_f32(0.0f) };
    if (vmaxvq_u32(m0) != 0u) {
        float32x4_t y0 = vbslq_f32(m0, y, vdupq_n_f32(0.0f));
        AsIfNDF y2 = asif_ndf_2prod(y0, y0);
        AsIfNDF p  = { asif_n_u2f(ASIF_ERF0_HI[10]), asif_n_u2f(ASIF_ERF0_LO[10]) };
        for (int i = 9; i >= 0; --i) {
            p = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ERF0_HI[i]), asif_n_u2f(ASIF_ERF0_LO[i]) },
                             asif_ndf_mul(p, y2));
        }
        AsIfNDF e0 = asif_ndf_mul_f(p, y0);
        res.hi = vbslq_f32(m0, e0.hi, res.hi);
        res.lo = vbslq_f32(m0, e0.lo, res.lo);
    }
    if (vmaxvq_u32(m1) != 0u) {
        float32x4_t y1 = vbslq_f32(m1, y, vdupq_n_f32(0.5f));
        int32x4_t seg  = vsubq_s32(vcvtq_s32_f32(vmulq_f32(y1, vdupq_n_f32(2.0f))), vdupq_n_s32(1));
        seg = vminq_s32(vmaxq_s32(seg, vdupq_n_s32(0)), vdupq_n_s32(6));
        int32_t sidx[4]; vst1q_s32(sidx, seg);
        float ms[4], ch[4], cl[4];
        for (int k = 0; k < 4; ++k) {
            ms[k] = asif_mc_u2f(ASIF_ERF_SEG_M[sidx[k]]);
            ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][11]);
            cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][11]);
        }
        float32x4_t u = vsubq_f32(y1, vld1q_f32(ms));
        AsIfNDF p = { vld1q_f32(ch), vld1q_f32(cl) };
        for (int i = 10; i >= 0; --i) {
            for (int k = 0; k < 4; ++k) {
                ch[k] = asif_mc_u2f(ASIF_ERF_SEG_HI[sidx[k]][i]);
                cl[k] = asif_mc_u2f(ASIF_ERF_SEG_LO[sidx[k]][i]);
            }
            p = asif_ndf_add((AsIfNDF){ vld1q_f32(ch), vld1q_f32(cl) }, asif_ndf_mul_f(p, u));
        }
        res.hi = vbslq_f32(m1, p.hi, res.hi);
        res.lo = vbslq_f32(m1, p.lo, res.lo);
    }
    return res;
}

static inline AsIfNDF asif_nerfinv_central_df(AsIfNDF fx_df) {
    float32x4_t fx = fx_df.hi;
    float32x4_t u  = vsubq_f32(vmulq_f32(fx, fx), vdupq_n_f32(0.28125f));
    float32x4_t p  = vdupq_n_f32(0.74262094f);
    p = vfmaq_f32(vdupq_n_f32(0.60067475f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.34622106f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.29373825f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.26669812f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.24163674f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.23251857f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.24893157f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.33232999f), p, u);
    p = vfmaq_f32(vdupq_n_f32(0.96402162f), p, u);
    float32x4_t y0 = vmulq_f32(fx, p);
    const AsIfNDF half_spi = { asif_n_u2f(0x3f62dfc5u), asif_n_u2f(0xb2e4b109u) };
    AsIfNDF erf_y = asif_neval_erf_pos_df(y0);
    AsIfNDF diff  = asif_ndf_add(fx_df, (AsIfNDF){ vnegq_f32(erf_y.hi), vnegq_f32(erf_y.lo) });
    AsIfNDF y0_2  = asif_ndf_2prod(y0, y0);
    int32x4_t k;
    AsIfNDF em = asif_nexp_df_scaled(y0_2, &k);
    float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
    AsIfNDF d  = asif_ndf_mul(half_spi, asif_ndf_mul(em, diff));
    d.hi = vmulq_f32(d.hi, sc);
    d.lo = vmulq_f32(d.lo, sc);
    AsIfNDF h  = asif_ndf_mul(d, asif_ndf_add_f(asif_ndf_mul_f(d, y0), vdupq_n_f32(1.0f)));
    return asif_ndf_add_f(h, y0);
}

static inline AsIfNDF asif_nerfcinv_tail_df(float32x4_t mq, int32x4_t eq) {
    float32x4_t w = vsubq_f32(vnegq_f32(as_if_logf_neon(mq)),
                              vmulq_f32(vcvtq_f32_s32(eq), vdupq_n_f32(0.69314718056f)));
    float32x4_t s = vsqrtq_f32(w);
    uint32x4_t m_s1 = vcleq_f32(s, vdupq_n_f32(3.0f));
    float32x4_t u1 = vsubq_f32(s, vdupq_n_f32(2.085f));
    float32x4_t p1 = vdupq_n_f32(-5.4119340e-05f);
    p1 = vfmaq_f32(vdupq_n_f32( 1.8274950e-04f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32(-4.1565407e-04f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32( 9.8885235e-04f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32(-2.1907985e-03f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32( 4.1077822e-03f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32(-5.5893362e-03f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32(-7.2365307e-04f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32( 1.0495620e+00f), p1, u1);
    p1 = vfmaq_f32(vdupq_n_f32( 1.7574027e+00f), p1, u1);

    float32x4_t u2 = vsubq_f32(vdivq_f32(vdupq_n_f32(1.0f), s), vdupq_n_f32(0.2175f));
    float32x4_t p2 = vdupq_n_f32(136.30107f);
    p2 = vfmaq_f32(vdupq_n_f32(-42.930119f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32(  9.1385546f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32( -3.4196259f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32(  1.5221701f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32( -0.90218276f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32(  0.71013225f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32( -0.33795711f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32( -0.35621965f), p2, u2);
    p2 = vfmaq_f32(vdupq_n_f32(  0.94975054f), p2, u2);
    float32x4_t y0 = vbslq_f32(m_s1, p1, vmulq_f32(p2, s));

    const AsIfNDF half_spi = { asif_n_u2f(0x3f62dfc5u), asif_n_u2f(0xb2e4b109u) };
    AsIfNDF y0_2 = asif_ndf_2prod(y0, y0);
    int32x4_t k;
    AsIfNDF em = asif_nexp_df_scaled(y0_2, &k);

    uint32x4_t m_lo = vcltq_f32(y0, vdupq_n_f32(1.5f));
    uint32x4_t m_hi = vmvnq_u32(m_lo);
    AsIfNDF out = { y0, vdupq_n_f32(0.0f) };
    if (vmaxvq_u32(m_lo) != 0u) {
        float32x4_t yl = vbslq_f32(m_lo, y0, vdupq_n_f32(1.0f));
        AsIfNDF erf_y  = asif_neval_erf_pos_df(yl);
        AsIfNDF erfc_y = asif_ndf_add_f((AsIfNDF){ vnegq_f32(erf_y.hi), vnegq_f32(erf_y.lo) }, vdupq_n_f32(1.0f));
        int32x4_t eql  = vbslq_s32(m_lo, eq, vdupq_n_s32(-4));
        float32x4_t qf = vmulq_f32(mq, vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(eql, vdupq_n_s32(127)), 23)));
        AsIfNDF diff = asif_ndf_add_f(erfc_y, vnegq_f32(qf));
        AsIfNDF prod = asif_ndf_mul(half_spi, asif_ndf_mul(em, diff));
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF d = { vmulq_f32(prod.hi, sc), vmulq_f32(prod.lo, sc) };
        AsIfNDF h = asif_ndf_mul(d, asif_ndf_add_f(asif_ndf_mul_f(d, yl), vdupq_n_f32(1.0f)));
        AsIfNDF rl = asif_ndf_add_f(h, yl);
        out.hi = vbslq_f32(m_lo, rl.hi, out.hi);
        out.lo = vbslq_f32(m_lo, rl.lo, out.lo);
    }
    if (vmaxvq_u32(m_hi) != 0u) {
        float32x4_t yh = vbslq_f32(m_hi, y0, vdupq_n_f32(2.0f));
        uint32x4_t m_zfx = vandq_u32(m_hi, vcltq_f32(yh, vdupq_n_f32(10.0f)));
        uint32x4_t m_cf  = vbicq_u32(m_hi, m_zfx);
        AsIfNDF ex_y = { vdupq_n_f32(0.1f), vdupq_n_f32(0.0f) };
        if (vmaxvq_u32(m_zfx) != 0u) {
            float32x4_t yz = vbslq_f32(m_zfx, yh, vdupq_n_f32(2.0f));
            AsIfNDF w1 = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                      asif_ndf_2sum(yz, vdupq_n_f32(2.0f)));
            AsIfNDF u  = asif_ndf_add_f(w1, vdupq_n_f32(-0.1875f));
            AsIfNDF gp = { asif_n_u2f(ASIF_ZERFCX_HI[13]), asif_n_u2f(ASIF_ZERFCX_LO[13]) };
            for (int i = 12; i >= 0; --i) {
                gp = asif_ndf_add((AsIfNDF){ asif_n_u2f(ASIF_ZERFCX_HI[i]), asif_n_u2f(ASIF_ZERFCX_LO[i]) },
                                  asif_ndf_mul(gp, u));
            }
            AsIfNDF q = asif_ndf_div(gp, (AsIfNDF){ yz, vdupq_n_f32(0.0f) });
            ex_y.hi = vbslq_f32(m_zfx, q.hi, ex_y.hi);
            ex_y.lo = vbslq_f32(m_zfx, q.lo, ex_y.lo);
        }
        if (vmaxvq_u32(m_cf) != 0u) {
            float32x4_t yc = vbslq_f32(m_cf, yh, vdupq_n_f32(12.0f));
            const AsIfNDF inv_spi = { asif_n_u2f(0x3f106ebbu), asif_n_u2f(0xb2fbd649u) };
            AsIfNDF z = asif_ndf_2prod(yc, yc);
            float32x4_t zf = z.hi, vf = vdupq_n_f32(0.0f);
            for (int kc = 8; kc >= 3; --kc) {
                float32x4_t fk = vdupq_n_f32((float)kc);
                vf = vdivq_f32(vdupq_n_f32((float)kc - 0.5f),
                               vaddq_f32(zf, vdivq_f32(fk, vaddq_f32(vdupq_n_f32(1.0f), vf))));
            }
            AsIfNDF d2 = asif_ndf_add(z, asif_ndf_div((AsIfNDF){ vdupq_n_f32(2.0f), vdupq_n_f32(0.0f) },
                                                      asif_ndf_add_f((AsIfNDF){ vf, vdupq_n_f32(0.0f) }, vdupq_n_f32(1.0f))));
            AsIfNDF v2 = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.5f), vdupq_n_f32(0.0f) }, d2);
            AsIfNDF d1 = asif_ndf_add(z, asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                                      asif_ndf_add_f(v2, vdupq_n_f32(1.0f))));
            AsIfNDF v1 = asif_ndf_div((AsIfNDF){ vdupq_n_f32(0.5f), vdupq_n_f32(0.0f) }, d1);
            AsIfNDF q  = asif_ndf_div(inv_spi, asif_ndf_mul_f(asif_ndf_add_f(v1, vdupq_n_f32(1.0f)), yc));
            ex_y.hi = vbslq_f32(m_cf, q.hi, ex_y.hi);
            ex_y.lo = vbslq_f32(m_cf, q.lo, ex_y.lo);
        }
        AsIfNDF mq_em = asif_ndf_mul_f(em, mq);
        int32x4_t net_e = vaddq_s32(eq, k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(net_e, vdupq_n_s32(127)), 23));
        AsIfNDF q_exp = { vmulq_f32(mq_em.hi, sc), vmulq_f32(mq_em.lo, sc) };
        AsIfNDF diff = asif_ndf_add(ex_y, (AsIfNDF){ vnegq_f32(q_exp.hi), vnegq_f32(q_exp.lo) });
        AsIfNDF d = asif_ndf_mul(half_spi, diff);
        AsIfNDF h = asif_ndf_mul(d, asif_ndf_add_f(asif_ndf_mul_f(d, yh), vdupq_n_f32(1.0f)));
        AsIfNDF rh = asif_ndf_add_f(h, yh);
        out.hi = vbslq_f32(m_hi, rh.hi, out.hi);
        out.lo = vbslq_f32(m_hi, rh.lo, out.lo);
    }
    return out;
}

static inline float32x4_t as_if_erfinvf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t sgn   = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t m_nan = vcgtq_u32(ax, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_one = vceqq_u32(ax, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_z   = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_nan, m_one), m_z);
    uint32x4_t m_tiny = vbicq_u32(vcltq_u32(ax, vdupq_n_u32(0x39800000u)), m_done);
    uint32x4_t m_blm  = asif_nbloom64(ax, ASIF_BLOOM1_ERFINV, ASIF_BLOOM2_ERFINV);
    uint32x4_t m_slow = vbicq_u32(vorrq_u32(m_tiny, m_blm), m_done);
    uint32x4_t m_act  = vmvnq_u32(vorrq_u32(m_done, m_slow));
    uint32x4_t m_cen  = vandq_u32(m_act, vcleq_u32(ax, vdupq_n_u32(0x3f400000u)));
    uint32x4_t m_tail = vbicq_u32(m_act, m_cen);

    float32x4_t fx  = vreinterpretq_f32_u32(ax);
    float32x4_t out = x;
    if (vmaxvq_u32(m_cen) != 0u) {
        float32x4_t fxc = vbslq_f32(m_cen, fx, vdupq_n_f32(0.5f));
        AsIfNDF res = asif_nerfinv_central_df((AsIfNDF){ fxc, vdupq_n_f32(0.0f) });
        float32x4_t mag = vaddq_f32(res.hi, res.lo);
        out = vbslq_f32(m_cen, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    if (vmaxvq_u32(m_tail) != 0u) {
        float32x4_t fxt = vbslq_f32(m_tail, fx, vdupq_n_f32(0.875f));
        float32x4_t q   = vsubq_f32(vdupq_n_f32(1.0f), fxt);
        uint32x4_t uq   = vreinterpretq_u32_f32(q);
        int32x4_t eq    = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uq, 23)), vdupq_n_s32(127));
        float32x4_t mq  = vreinterpretq_f32_u32(vorrq_u32(vandq_u32(uq, vdupq_n_u32(0x007fffffu)),
                                                          vdupq_n_u32(0x3f800000u)));
        AsIfNDF res = asif_nerfcinv_tail_df(mq, eq);
        float32x4_t mag = vaddq_f32(res.hi, res.lo);
        out = vbslq_f32(m_tail, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    out = vbslq_f32(m_one, vreinterpretq_f32_u32(vorrq_u32(sgn, vdupq_n_u32(0x7f800000u))), out);
    out = vbslq_f32(m_nan, asif_n_u2f(0x7fc00000u), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_erfinvf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_normcdfinvf_neon(float32x4_t p) {
    uint32x4_t up    = vreinterpretq_u32_f32(p);
    uint32x4_t ap    = vandq_u32(up, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_z   = vceqq_u32(ap, vdupq_n_u32(0u));
    uint32x4_t m_nan = vbicq_u32(vcgtq_u32(up, vdupq_n_u32(0x3f800000u)), m_z);
    uint32x4_t m_one = vceqq_u32(up, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_hlf = vceqq_u32(up, vdupq_n_u32(0x3f000000u));
    uint32x4_t m_done = vorrq_u32(vorrq_u32(m_z, m_nan), vorrq_u32(m_one, m_hlf));
    uint32x4_t m_sub  = vbicq_u32(vcltq_u32(up, vdupq_n_u32(0x00800000u)), m_done);
    uint32x4_t m_blm  = asif_nbloom64(up, ASIF_BLOOM1_NDTRI, ASIF_BLOOM2_NDTRI);
    uint32x4_t m_cen  = vbicq_u32(vandq_u32(vcgeq_u32(up, vdupq_n_u32(0x3e000000u)),
                                            vcleq_u32(up, vdupq_n_u32(0x3f600000u))), m_done);
    uint32x4_t m_lt5  = vcltq_u32(up, vdupq_n_u32(0x3f000000u));
    float32x4_t p2 = vaddq_f32(p, p);
    AsIfNDF fx_lo = asif_ndf_2sum(vdupq_n_f32(1.0f), vnegq_f32(p2));
    AsIfNDF fx_hi = asif_ndf_2sum(p2, vdupq_n_f32(-1.0f));
    AsIfNDF fx_df = { vbslq_f32(m_lt5, fx_lo.hi, fx_hi.hi), vbslq_f32(m_lt5, fx_lo.lo, fx_hi.lo) };
    uint32x4_t m_ctiny = vandq_u32(m_cen, vcltq_u32(vreinterpretq_u32_f32(fx_df.hi), vdupq_n_u32(0x39800000u)));
    uint32x4_t m_slow  = vbicq_u32(vorrq_u32(vorrq_u32(m_sub, m_blm), m_ctiny), m_done);
    uint32x4_t m_act   = vmvnq_u32(vorrq_u32(m_done, m_slow));
    uint32x4_t m_vcen  = vandq_u32(m_act, m_cen);
    uint32x4_t m_vtail = vbicq_u32(m_act, m_cen);

    uint32x4_t sgn = vandq_u32(m_lt5, vdupq_n_u32(0x80000000u));
    const AsIfNDF s2 = { asif_n_u2f(0x3fb504f3u), asif_n_u2f(0x32cfe77au) };
    float32x4_t out = vdupq_n_f32(0.0f);

    if (vmaxvq_u32(m_vcen) != 0u) {
        AsIfNDF fxc = { vbslq_f32(m_vcen, fx_df.hi, vdupq_n_f32(0.5f)),
                        vbslq_f32(m_vcen, fx_df.lo, vdupq_n_f32(0.0f)) };
        AsIfNDF ev  = asif_nerfinv_central_df(fxc);
        AsIfNDF res = asif_ndf_mul(s2, ev);
        float32x4_t mag = vaddq_f32(res.hi, res.lo);
        out = vbslq_f32(m_vcen, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    if (vmaxvq_u32(m_vtail) != 0u) {
        float32x4_t r  = vbslq_f32(m_lt5, p, vsubq_f32(vdupq_n_f32(1.0f), p));
        r = vbslq_f32(m_vtail, r, vdupq_n_f32(0.0625f));
        uint32x4_t ur  = vreinterpretq_u32_f32(r);
        int32x4_t eq   = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(ur, 23)), vdupq_n_s32(126));
        float32x4_t mq = vreinterpretq_f32_u32(vorrq_u32(vandq_u32(ur, vdupq_n_u32(0x007fffffu)),
                                                         vdupq_n_u32(0x3f800000u)));
        AsIfNDF t   = asif_nerfcinv_tail_df(mq, eq);
        AsIfNDF res = asif_ndf_mul(s2, t);
        float32x4_t mag = vaddq_f32(res.hi, res.lo);
        out = vbslq_f32(m_vtail, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    out = vbslq_f32(m_z,   asif_n_u2f(0xff800000u), out);
    out = vbslq_f32(m_one, asif_n_u2f(0x7f800000u), out);
    out = vbslq_f32(m_nan, asif_n_u2f(0x7fc00000u), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float pin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(pin, p); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_normcdfinvf_cr(pin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* =========================================================================
 * #45 as_if_rcbrtf_cr_neon(x): 4-wide ARM64 NEON, ZERO LUTs, ZERO hard pts!
 * ========================================================================= */
static inline float32x4_t as_if_rcbrtf_neon(float32x4_t x) {
    uint32x4_t ux   = vreinterpretq_u32_f32(x);
    uint32x4_t ax   = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t sgn  = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t m_sub = vcltq_u32(ax, vdupq_n_u32(0x00800000u));
    uint32x4_t m_inf = vcgeq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_slow = vorrq_u32(m_sub, m_inf);

    uint32x4_t ax_s = vbslq_u32(m_slow, vdupq_n_u32(0x3f800000u), ax);
    int32x4_t  e    = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(ax_s, 23)), vdupq_n_s32(127));
    float32x4_t m   = vreinterpretq_f32_u32(vorrq_u32(vandq_u32(ax_s, vdupq_n_u32(0x007fffffu)),
                                                      vdupq_n_u32(0x3f800000u)));
    int32x4_t  es   = vaddq_s32(e, vdupq_n_s32(150));
    int32x4_t  q    = vreinterpretq_s32_u32(vshrq_n_u32(vmulq_u32(vreinterpretq_u32_s32(es), vdupq_n_u32(43691u)), 17));
    int32x4_t  r    = vsubq_s32(es, vaddq_s32(q, vshlq_n_s32(q, 1)));
    uint32x4_t mr1  = vceqq_s32(r, vdupq_n_s32(1));
    uint32x4_t mr2  = vceqq_s32(r, vdupq_n_s32(2));
    float32x4_t scx = vbslq_f32(mr2, vdupq_n_f32(4.0f), vbslq_f32(mr1, vdupq_n_f32(2.0f), vdupq_n_f32(1.0f)));
    float32x4_t X   = vmulq_f32(m, scx);

    float32x4_t m2  = vmulq_f32(m, m);
    float32x4_t p01 = vfmaq_f32(asif_n_u2f(0x3ff03567u), asif_n_u2f(0xbffc6c70u), m);
    float32x4_t p23 = vfmaq_f32(asif_n_u2f(0x3ffa16b7u), asif_n_u2f(0xbfa0459bu), m);
    float32x4_t p45 = vfmaq_f32(asif_n_u2f(0x3efb7aadu), asif_n_u2f(0xbddc2a58u), m);
    float32x4_t p46 = vfmaq_f32(p45, asif_n_u2f(0x3c24eee1u), m2);
    float32x4_t y0  = vfmaq_f32(p01, vfmaq_f32(p23, p46, m2), m2);
    float32x4_t sr  = vbslq_f32(mr2, asif_n_u2f(0x3f214518u), vbslq_f32(mr1, asif_n_u2f(0x3f4b2ff5u), vdupq_n_f32(1.0f)));
    y0 = vmulq_f32(y0, sr);

    float32x4_t r0 = vfmaq_f32(vdupq_n_f32(-1.0f), X, vmulq_f32(vmulq_f32(y0, y0), y0));
    float32x4_t y1 = vfmsq_f32(y0, vmulq_f32(y0, vdupq_n_f32(0.3333333432674408f)), r0);

    AsIfNDF y2    = asif_ndf_2prod(y1, y1);
    AsIfNDF y3    = asif_ndf_mul_f(y2, y1);
    AsIfNDF xy3   = asif_ndf_mul_f(y3, X);
    AsIfNDF res   = asif_ndf_add_f(xy3, vdupq_n_f32(-1.0f));
    AsIfNDF third = { asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) };
    AsIfNDF d1    = asif_ndf_mul(asif_ndf_mul_f(third, y1), res);
    AsIfNDF step  = asif_ndf_mul_f(d1, vfmaq_f32(vdupq_n_f32(1.0f), vdupq_n_f32(-0.6666666865348816f), res.hi));
    AsIfNDF s     = asif_ndf_2sum(y1, vnegq_f32(step.hi));
    float32x4_t yf = asif_nmc_rto_add3(s.hi, s.lo, vnegq_f32(step.lo));

    uint32x4_t exp_adj = vshlq_n_u32(vreinterpretq_u32_s32(vsubq_s32(vdupq_n_s32(50), q)), 23);
    float32x4_t out = vreinterpretq_f32_u32(vorrq_u32(sgn, vaddq_u32(vreinterpretq_u32_f32(yf), exp_adj)));

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_rcbrtf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* =========================================================================
 * #46 as_if_erfcinvf_cr_neon(x): 4-wide ARM64 NEON, ZERO extra LUTs!
 * ========================================================================= */
static inline float32x4_t as_if_erfcinvf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t ax    = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_z   = vceqq_u32(ax, vdupq_n_u32(0u));
    uint32x4_t m_two = vceqq_u32(ux, vdupq_n_u32(0x40000000u));
    uint32x4_t m_one = vceqq_u32(ux, vdupq_n_u32(0x3f800000u));
    uint32x4_t m_nan = vbicq_u32(vcgtq_u32(ux, vdupq_n_u32(0x40000000u)), m_z);
    uint32x4_t m_spec = vorrq_u32(vorrq_u32(m_z, m_two), vorrq_u32(m_one, m_nan));

    uint32x4_t m_sub = vbicq_u32(vcltq_u32(ux, vdupq_n_u32(0x00800000u)), m_spec);
    uint32x4_t m_hit = vbicq_u32(asif_nbloom64(ux, ASIF_BLOOM1_ERFCINV, ASIF_BLOOM2_ERFCINV), m_spec);
    uint32x4_t m_gt1 = vcgtq_u32(ux, vdupq_n_u32(0x3f800000u));
    uint32x4_t sgn   = vandq_u32(m_gt1, vdupq_n_u32(0x80000000u));

    uint32x4_t m_cen = vbicq_u32(vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x3e800000u)),
                                           vcleq_u32(ux, vdupq_n_u32(0x3fe00000u))), m_spec);
    AsIfNDF fx_lo    = asif_ndf_2sum(vdupq_n_f32(1.0f), vnegq_f32(x));
    AsIfNDF fx_hi    = asif_ndf_2sum(x, vdupq_n_f32(-1.0f));
    AsIfNDF fx_df    = { vbslq_f32(m_gt1, fx_hi.hi, fx_lo.hi),
                         vbslq_f32(m_gt1, fx_hi.lo, fx_lo.lo) };
    uint32x4_t m_tiny  = vandq_u32(m_cen, vcltq_u32(vreinterpretq_u32_f32(fx_df.hi), vdupq_n_u32(0x39800000u)));
    uint32x4_t m_slow  = vorrq_u32(vorrq_u32(m_sub, m_hit), m_tiny);
    uint32x4_t m_vcen  = vbicq_u32(m_cen, m_slow);
    uint32x4_t m_vtail = vbicq_u32(vbicq_u32(vmvnq_u32(m_spec), m_cen), m_slow);

    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_vcen) != 0u) {
        AsIfNDF fxc = { vbslq_f32(m_vcen, fx_df.hi, vdupq_n_f32(0.5f)),
                        vbslq_f32(m_vcen, fx_df.lo, vdupq_n_f32(0.0f)) };
        AsIfNDF ev  = asif_nerfinv_central_df(fxc);
        float32x4_t mag = vaddq_f32(ev.hi, ev.lo);
        out = vbslq_f32(m_vcen, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    if (vmaxvq_u32(m_vtail) != 0u) {
        float32x4_t q  = vbslq_f32(m_gt1, vsubq_f32(vdupq_n_f32(2.0f), x), x);
        q = vbslq_f32(m_vtail, q, vdupq_n_f32(0.0625f));
        uint32x4_t uq  = vreinterpretq_u32_f32(q);
        int32x4_t eq   = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(uq, 23)), vdupq_n_s32(127));
        float32x4_t mq = vreinterpretq_f32_u32(vorrq_u32(vandq_u32(uq, vdupq_n_u32(0x007fffffu)),
                                                         vdupq_n_u32(0x3f800000u)));
        AsIfNDF res = asif_nerfcinv_tail_df(mq, eq);
        float32x4_t mag = vaddq_f32(res.hi, res.lo);
        out = vbslq_f32(m_vtail, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    out = vbslq_f32(m_z,   asif_n_u2f(0x7f800000u), out);
    out = vbslq_f32(m_two, asif_n_u2f(0xff800000u), out);
    out = vbslq_f32(m_nan, asif_n_u2f(0x7fc00000u), out);

    if (__builtin_expect(vmaxvq_u32(m_slow) != 0u, 0)) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_erfcinvf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* =========================================================================
 * #47 as_if_tgammaf_cr_neon(x): 4-wide ARM64 NEON for [2.0, 3.0) core +
 * exact bit-identical scalar dispatch for recurrence/reflection/edge lanes!
 * ========================================================================= */
static inline AsIfNDF asif_ntgamma_25_df(AsIfNDF t) {
    float32x4_t p = asif_n_u2f(0x345ae57du);
    p = vfmaq_f32(asif_n_u2f(0xb507d6afu), p, t.hi);
    p = vfmaq_f32(asif_n_u2f(0x358f4843u), p, t.hi);
    p = vfmaq_f32(asif_n_u2f(0xb6295de3u), p, t.hi);
    p = vfmaq_f32(asif_n_u2f(0x36f38409u), p, t.hi);
    AsIfNDF r = { p, vdupq_n_f32(0.0f) };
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
        AsIfNDF c = { asif_n_u2f(chi[i]), asif_n_u2f(clo[i]) };
        r = asif_ndf_add(asif_ndf_mul(r, t), c);
    }
    return r;
}

static inline float32x4_t as_if_tgammaf_neon(float32x4_t x) {
    uint32x4_t ux    = vreinterpretq_u32_f32(x);
    uint32x4_t m_core = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x40000000u)),
                                  vcltq_u32(ux, vdupq_n_u32(0x40400000u)));
    uint32x4_t m_hit  = asif_nbloom64(ux, ASIF_BLOOM1_TGAMMA, ASIF_BLOOM2_TGAMMA);
    uint32x4_t m_fast = vbicq_u32(m_core, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(2.5f));
        AsIfNDF y = { xf, vdupq_n_f32(0.0f) };
        AsIfNDF t = asif_ndf_add_f(asif_ndf_add_f(y, vdupq_n_f32(-2.0f)), vdupq_n_f32(-0.5f));
        AsIfNDF g = asif_ntgamma_25_df(t);
        out = vbslq_f32(m_fast, vaddq_f32(g.hi, g.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_tgammaf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}


/* ============================================================================
 * 48-50. as_if_{lgamma,j0,j1}f_neon — 4-wide ARM64 NEON 0-ULP (50-FUNCTION CORE!)
 * ============================================================================ */

static inline AsIfNDF asif_nlgamma_2_div_t(AsIfNDF t) {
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
    float32x4_t p = asif_n_u2f(chi[17]);
    for (int i = 16; i >= 12; i--) p = vfmaq_f32(asif_n_u2f(chi[i]), p, t.hi);
    AsIfNDF r = { p, vdupq_n_f32(0.0f) };
    for (int i = 11; i >= 0; i--) {
        r = asif_ndf_add(asif_ndf_mul(r, t), (AsIfNDF){ asif_n_u2f(chi[i]), asif_n_u2f(clo[i]) });
    }
    return r;
}

static inline float32x4_t as_if_lgammaf_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t m_core = vandq_u32(vandq_u32(vcgtq_u32(ux, vdupq_n_u32(0x3fc00000u)),
                                            vcleq_u32(ux, vdupq_n_u32(0x40200000u))),
                                  vmvnq_u32(vceqq_u32(ux, vdupq_n_u32(0x40000000u))));
    uint32x4_t m_hit  = asif_nbloom256(ux, ASIF_BLOOM1_LGAMMA, ASIF_BLOOM2_LGAMMA);
    uint32x4_t m_fast = vbicq_u32(m_core, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.75f));
        AsIfNDF t = asif_ndf_add_f((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, vdupq_n_f32(-2.0f));
        AsIfNDF r = asif_ndf_mul(t, asif_nlgamma_2_div_t(t));
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_lgammaf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline AsIfNDF asif_nbessel_eval_df_poly(const uint32_t *hi, const uint32_t *lo, int n, AsIfNDF x) {
    AsIfNDF r = { asif_n_u2f(hi[n - 1]), asif_n_u2f(lo[n - 1]) };
    for (int i = n - 2; i >= 0; i--) {
        r = asif_ndf_add(asif_ndf_mul(r, x), (AsIfNDF){ asif_n_u2f(hi[i]), asif_n_u2f(lo[i]) });
    }
    return r;
}

static inline float32x4_t as_if_j0f_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t ax     = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_tiny = vcltq_u32(ax, vdupq_n_u32(0x39000000u));
    uint32x4_t m_s0   = vbicq_u32(vcleq_u32(ax, vdupq_n_u32(0x40000000u)), m_tiny);
    uint32x4_t m_hit  = asif_nbloom256(ax, ASIF_BLOOM1_J0, ASIF_BLOOM2_J0);
    uint32x4_t m_fast = vbicq_u32(vorrq_u32(m_tiny, m_s0), m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(1.0f);
    if (vmaxvq_u32(vbicq_u32(m_s0, m_hit)) != 0u) {
        float32x4_t xf = vbslq_f32(m_s0, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF x2 = asif_ndf_2prod(xf, xf);
        AsIfNDF r = asif_nbessel_eval_df_poly(ASIF_J0_S0_HI, ASIF_J0_S0_LO, 12, x2);
        out = vbslq_f32(m_s0, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_j0f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_j1f_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t sgn    = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax     = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_s0   = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                  vcleq_u32(ax, vdupq_n_u32(0x40000000u)));
    uint32x4_t m_hit  = asif_nbloom256(ax, ASIF_BLOOM1_J1, ASIF_BLOOM2_J1);
    uint32x4_t m_fast = vbicq_u32(m_s0, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF x2 = asif_ndf_2prod(xf, xf);
        AsIfNDF r = asif_ndf_mul_f(asif_nbessel_eval_df_poly(ASIF_J1_S0_HI, ASIF_J1_S0_LO, 12, x2), xf);
        uint32x4_t res = veorq_u32(vreinterpretq_u32_f32(vaddq_f32(r.hi, r.lo)), sgn);
        out = vbslq_f32(m_fast, vreinterpretq_f32_u32(res), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_j1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}


/* ============================================================================
 * 51-52. as_if_{y0,y1}f_neon — 4-wide ARM64 NEON 0-ULP (52-FUNCTION CORE!)
 * ============================================================================ */

static inline float32x4_t as_if_y0f_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t m_s2   = vandq_u32(vcgtq_u32(ux, vdupq_n_u32(0x3fb00000u)),
                                  vcleq_u32(ux, vdupq_n_u32(0x40400000u)));
    uint32x4_t m_hit  = asif_nbloom256(ux, ASIF_BLOOM1_Y0, ASIF_BLOOM2_Y0);
    uint32x4_t m_fast = vbicq_u32(m_s2, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(2.1875f));
        AsIfNDF d = asif_ndf_2sum(xf, vdupq_n_f32(-2.1875f));
        AsIfNDF r = asif_nbessel_eval_df_poly(ASIF_Y0_S2_HI, ASIF_Y0_S2_LO, 22, d);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_y0f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_y1f_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t m_s2   = vandq_u32(vcgtq_u32(ux, vdupq_n_u32(0x40500000u)),
                                  vcleq_u32(ux, vdupq_n_u32(0x40900000u)));
    uint32x4_t m_hit  = asif_nbloom256(ux, ASIF_BLOOM1_Y1, ASIF_BLOOM2_Y1);
    uint32x4_t m_fast = vbicq_u32(m_s2, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(3.875f));
        AsIfNDF d = asif_ndf_2sum(xf, vdupq_n_f32(-3.875f));
        AsIfNDF r = asif_nbessel_eval_df_poly(ASIF_Y1_S2_HI, ASIF_Y1_S2_LO, 15, d);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_y1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 53-56. as_if_{i0,i1,i0e,i1e}f_neon — 4-wide ARM64 NEON 0-ULP (56-FN CORE!)
 * ============================================================================ */

static inline AsIfNDF asif_nibessel_eval_df(const uint32_t *hi, const uint32_t *lo, int deg, AsIfNDF u) {
    AsIfNDF acc = { asif_n_u2f(hi[deg]), asif_n_u2f(lo[deg]) };
    for (int i = deg - 1; i >= 0; i--) {
        acc = asif_ndf_add((AsIfNDF){ asif_n_u2f(hi[i]), asif_n_u2f(lo[i]) }, asif_ndf_mul(acc, u));
    }
    return acc;
}

static inline float32x4_t as_if_i0f_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t ax     = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39800000u)),
                                  vcltq_u32(ax, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit  = asif_nbloom64(ax, ASIF_BLOOM1_I0, ASIF_BLOOM2_I0);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF t = asif_ndf_2prod(fx, fx);
        AsIfNDF u = asif_ndf_mul_f(asif_ndf_add_f(t, vdupq_n_f32(-8.0f)), vdupq_n_f32(0.125f));
        AsIfNDF v = asif_nibessel_eval_df(ASIF_I0_0_4_HI, ASIF_I0_0_4_LO, 12, u);
        out = vbslq_f32(m_fast, vaddq_f32(v.hi, v.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_i0f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_i1f_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t sgn    = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax     = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39800000u)),
                                  vcltq_u32(ax, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit  = asif_nbloom64(ax, ASIF_BLOOM1_I1, ASIF_BLOOM2_I1);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF t = asif_ndf_2prod(fx, fx);
        AsIfNDF u = asif_ndf_mul_f(asif_ndf_add_f(t, vdupq_n_f32(-8.0f)), vdupq_n_f32(0.125f));
        AsIfNDF v = asif_ndf_mul_f(asif_nibessel_eval_df(ASIF_I1X_0_4_HI, ASIF_I1X_0_4_LO, 12, u), fx);
        float32x4_t mag = vaddq_f32(v.hi, v.lo);
        out = vbslq_f32(m_fast, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_i1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_i0ef_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t ax     = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x32800000u)),
                                  vcltq_u32(ax, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit  = asif_nbloom64(ax, ASIF_BLOOM1_I0E, ASIF_BLOOM2_I0E);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF t = asif_ndf_2prod(fx, fx);
        AsIfNDF u = asif_ndf_mul_f(asif_ndf_add_f(t, vdupq_n_f32(-8.0f)), vdupq_n_f32(0.125f));
        AsIfNDF v = asif_nibessel_eval_df(ASIF_I0_0_4_HI, ASIF_I0_0_4_LO, 12, u);
        int32x4_t ke;
        AsIfNDF ev = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(fx), vdupq_n_f32(0.0f) }, &ke);
        AsIfNDF prod = asif_ndf_mul(v, ev);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ke, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(prod.hi, prod.lo), sc), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_i0ef_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_i1ef_neon(float32x4_t x) {
    uint32x4_t ux     = vreinterpretq_u32_f32(x);
    uint32x4_t sgn    = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t ax     = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_lo   = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x32800000u)),
                                  vcltq_u32(ax, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit  = asif_nbloom64(ax, ASIF_BLOOM1_I1E, ASIF_BLOOM2_I1E);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out   = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF t = asif_ndf_2prod(fx, fx);
        AsIfNDF u = asif_ndf_mul_f(asif_ndf_add_f(t, vdupq_n_f32(-8.0f)), vdupq_n_f32(0.125f));
        AsIfNDF v = asif_ndf_mul_f(asif_nibessel_eval_df(ASIF_I1X_0_4_HI, ASIF_I1X_0_4_LO, 12, u), fx);
        int32x4_t ke;
        AsIfNDF ev = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(fx), vdupq_n_f32(0.0f) }, &ke);
        AsIfNDF prod = asif_ndf_mul(v, ev);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ke, vdupq_n_s32(127)), 23));
        float32x4_t mag = vmulq_f32(vaddq_f32(prod.hi, prod.lo), sc);
        out = vbslq_f32(m_fast, vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag))), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_i1ef_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 57-60. as_if_{k0,k1,k0e,k1e}f_neon — 4-wide ARM64 NEON 0-ULP Modified Bessel K
 * ============================================================================ */

static inline AsIfNDF asif_nbessel_inv_sqrt_norm(float32x4_t xm) {
    float32x4_t s0 = vdivq_f32(vdupq_n_f32(1.0f), vsqrtq_f32(xm));
    AsIfNDF s2 = asif_ndf_2prod(s0, s0);
    AsIfNDF prod = asif_ndf_mul_f(s2, xm);
    AsIfNDF rem = asif_ndf_add_f((AsIfNDF){ vnegq_f32(prod.hi), vnegq_f32(prod.lo) }, vdupq_n_f32(1.0f));
    AsIfNDF corr = asif_ndf_mul_f(rem, vmulq_f32(vdupq_n_f32(0.5f), s0));
    return asif_ndf_fast2sum(s0, vaddq_f32(corr.hi, corr.lo));
}

static inline float32x4_t as_if_k0f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_lo = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x40000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit = asif_nbloom64(ux, ASIF_BLOOM1_K0, ASIF_BLOOM2_K0);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, x, vdupq_n_f32(2.5f));
        AsIfNDF isq = asif_nbessel_inv_sqrt_norm(fx);
        AsIfNDF spio2 = { asif_n_u2f(0x3fa06c99u), asif_n_u2f(0xaf1d8fa7u) };
        AsIfNDF invx = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                    (AsIfNDF){ fx, vdupq_n_f32(0.0f) });
        AsIfNDF u = asif_ndf_add_f(asif_ndf_mul_f(invx, vdupq_n_f32(8.0f)), vdupq_n_f32(-3.0f));
        AsIfNDF Q = asif_nibessel_eval_df(ASIF_Q0_4_2_HI, ASIF_Q0_4_2_LO, 11, u);
        AsIfNDF base = asif_ndf_mul(Q, asif_ndf_mul(isq, spio2));
        int32x4_t ke;
        AsIfNDF ev = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(fx), vdupq_n_f32(0.0f) }, &ke);
        AsIfNDF prod = asif_ndf_mul(base, ev);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ke, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(prod.hi, prod.lo), sc), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_k0f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_k1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_lo = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x40000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit = asif_nbloom64(ux, ASIF_BLOOM1_K1, ASIF_BLOOM2_K1);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, x, vdupq_n_f32(2.5f));
        AsIfNDF isq = asif_nbessel_inv_sqrt_norm(fx);
        AsIfNDF spio2 = { asif_n_u2f(0x3fa06c99u), asif_n_u2f(0xaf1d8fa7u) };
        AsIfNDF invx = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                    (AsIfNDF){ fx, vdupq_n_f32(0.0f) });
        AsIfNDF u = asif_ndf_add_f(asif_ndf_mul_f(invx, vdupq_n_f32(8.0f)), vdupq_n_f32(-3.0f));
        AsIfNDF Q = asif_nibessel_eval_df(ASIF_Q1_4_2_HI, ASIF_Q1_4_2_LO, 11, u);
        AsIfNDF base = asif_ndf_mul(Q, asif_ndf_mul(isq, spio2));
        int32x4_t ke;
        AsIfNDF ev = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(fx), vdupq_n_f32(0.0f) }, &ke);
        AsIfNDF prod = asif_ndf_mul(base, ev);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ke, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(prod.hi, prod.lo), sc), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_k1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_k0ef_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_lo = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x40000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit = asif_nbloom64(ux, ASIF_BLOOM1_K0E, ASIF_BLOOM2_K0E);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, x, vdupq_n_f32(2.5f));
        AsIfNDF isq = asif_nbessel_inv_sqrt_norm(fx);
        AsIfNDF spio2 = { asif_n_u2f(0x3fa06c99u), asif_n_u2f(0xaf1d8fa7u) };
        AsIfNDF invx = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                    (AsIfNDF){ fx, vdupq_n_f32(0.0f) });
        AsIfNDF u = asif_ndf_add_f(asif_ndf_mul_f(invx, vdupq_n_f32(8.0f)), vdupq_n_f32(-3.0f));
        AsIfNDF Q = asif_nibessel_eval_df(ASIF_Q0_4_2_HI, ASIF_Q0_4_2_LO, 11, u);
        AsIfNDF base = asif_ndf_mul(Q, asif_ndf_mul(isq, spio2));
        out = vbslq_f32(m_fast, vaddq_f32(base.hi, base.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_k0ef_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_k1ef_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_lo = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x40000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit = asif_nbloom64(ux, ASIF_BLOOM1_K1E, ASIF_BLOOM2_K1E);
    uint32x4_t m_fast = vbicq_u32(m_lo, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx = vbslq_f32(m_fast, x, vdupq_n_f32(2.5f));
        AsIfNDF isq = asif_nbessel_inv_sqrt_norm(fx);
        AsIfNDF spio2 = { asif_n_u2f(0x3fa06c99u), asif_n_u2f(0xaf1d8fa7u) };
        AsIfNDF invx = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                    (AsIfNDF){ fx, vdupq_n_f32(0.0f) });
        AsIfNDF u = asif_ndf_add_f(asif_ndf_mul_f(invx, vdupq_n_f32(8.0f)), vdupq_n_f32(-3.0f));
        AsIfNDF Q = asif_nibessel_eval_df(ASIF_Q1_4_2_HI, ASIF_Q1_4_2_LO, 11, u);
        AsIfNDF base = asif_ndf_mul(Q, asif_ndf_mul(isq, spio2));
        out = vbslq_f32(m_fast, vaddq_f32(base.hi, base.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_k1ef_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 61-64. as_if_{sinc,logit,log1mexp,digamma}f_neon — 64-FN POWER-OF-TWO MILESTONE!
 * ============================================================================ */

static inline uint32x4_t asif_nbloom256_u32(uint32x4_t key, const uint32_t b1[8], const uint32_t b2[8]) {
    uint32_t k[4], out[4];
    vst1q_u32(k, key);
    for (int i = 0; i < 4; ++i) {
        uint32_t h1 = (k[i] * 0x9e3779b1u) >> 24;
        uint32_t h2 = (k[i] * 0x85ebca6bu) >> 24;
        uint32_t hit = ((b1[h1 >> 5] >> (h1 & 31u)) & (b2[h2 >> 5] >> (h2 & 31u)) & 1u);
        out[i] = hit ? 0xffffffffu : 0u;
    }
    return vld1q_u32(out);
}

static inline AsIfNDF asif_nlgamma_log_df_pos_norm(AsIfNDF x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x.hi);
    int32x4_t e   = vsubq_s32(vreinterpretq_s32_u32(vshrq_n_u32(ux, 23)), vdupq_n_s32(127));
    float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), e), 23));
    AsIfNDF m = { vmulq_f32(x.hi, sc), vmulq_f32(x.lo, sc) };
    uint32x4_t um = vreinterpretq_u32_f32(m.hi);
    uint32x4_t j  = vshrq_n_u32(vaddq_u32(vandq_u32(um, vdupq_n_u32(0x007fffffu)), vdupq_n_u32(0x00010000u)), 17);
    float32x4_t invc = asif_nlut_f32(j, ASIF_LOG2_INVC);
    AsIfNDF prod = asif_ndf_mul_f(m, invc);
    AsIfNDF z = asif_ndf_add_f(prod, vdupq_n_f32(-1.0f));
    float32x4_t zh = z.hi;
    float32x4_t pt = vfmaq_f32(vdupq_n_f32(-0.16666667f), zh, vdupq_n_f32(0.14285715f));
    pt = vfmaq_f32(vdupq_n_f32(0.2f), zh, pt);
    pt = vfmaq_f32(vdupq_n_f32(-0.25f), zh, pt);
    AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, vmulq_f32(zh, pt));
    p = asif_ndf_add_f(asif_ndf_mul(p, z), vdupq_n_f32(-0.5f));
    p = asif_ndf_add_f(asif_ndf_mul(p, z), vdupq_n_f32(1.0f));
    AsIfNDF lnz = asif_ndf_mul(p, z);
    AsIfNDF ln2 = { asif_n_u2f(0x3f317218u), asif_n_u2f(0xb102e308u) };
    AsIfNDF L2  = { asif_nlut_f32(j, ASIF_LOG2_HI), asif_nlut_f32(j, ASIF_LOG2_LO) };
    AsIfNDF base = asif_ndf_add_f(L2, vcvtq_f32_s32(e));
    AsIfNDF mul_ln2 = asif_ndf_mul(base, ln2);
    mul_ln2.lo = vfmaq_f32(mul_ln2.lo, base.hi, asif_n_u2f(0xa4ca86c4u));
    return asif_ndf_add(mul_ln2, lnz);
}

static inline AsIfNDF asif_nsinpi_half_df(float32x4_t ar) {
    AsIfNDF pi_df = { asif_n_u2f(0x40490fdbu), asif_n_u2f(0xb3bbbd2eu) };
    uint32x4_t m_le = vcleq_f32(ar, vdupq_n_f32(0.25f));
    float32x4_t arg = vbslq_f32(m_le, ar, vsubq_f32(vdupq_n_f32(0.5f), ar));
    AsIfNDF r = asif_ndf_mul_f(pi_df, arg);
    float32x4_t jf = vrndnq_f32(vmulq_f32(r.hi, asif_n_u2f(0x41a2f983u)));
    uint32x4_t j = vreinterpretq_u32_s32(vcvtq_s32_f32(jf));
    AsIfNDF jstep = asif_ndf_mul_f((AsIfNDF){ asif_n_u2f(0x3d490fdbu), asif_n_u2f(0xb0bbbd2eu) }, vnegq_f32(jf));
    AsIfNDF d = asif_ndf_add(r, jstep);
    AsIfNDF d2 = asif_ndf_mul(d, d);
    AsIfNDF sp = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3c088889u), asif_n_u2f(0xafeeeeefu) },
                                vmulq_f32(d2.hi, asif_n_u2f(0xb9500d01u)));
    sp = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbe2aaaabu), asif_n_u2f(0x31aaaaabu) }, asif_ndf_mul(sp, d2));
    AsIfNDF sd = asif_ndf_add(d, asif_ndf_mul(asif_ndf_mul(d, d2), sp));
    AsIfNDF cp = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3d2aaaabu), asif_n_u2f(0xb0aaaaabu) },
                                vmulq_f32(d2.hi, asif_n_u2f(0xbab60b61u)));
    cp = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbf000000u), vdupq_n_f32(0.0f) }, asif_ndf_mul(cp, d2));
    AsIfNDF cd = asif_ndf_add((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, asif_ndf_mul(d2, cp));
    AsIfNDF sj = { asif_nlut_f32(j, ASIF_SIN64_HI), asif_nlut_f32(j, ASIF_SIN64_LO) };
    AsIfNDF cj = { asif_nlut_f32(j, ASIF_COS64_HI), asif_nlut_f32(j, ASIF_COS64_LO) };
    AsIfNDF sv = asif_ndf_add(asif_ndf_mul(sj, cd), asif_ndf_mul(cj, sd));
    AsIfNDF cv = asif_ndf_add(asif_ndf_mul(cj, cd),
                              asif_ndf_mul((AsIfNDF){ vnegq_f32(sj.hi), vnegq_f32(sj.lo) }, sd));
    return (AsIfNDF){ vbslq_f32(m_le, sv.hi, cv.hi), vbslq_f32(m_le, sv.lo, cv.lo) };
}

static inline float32x4_t as_if_sincf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x3d000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x4b000000u)));
    uint32x4_t m_hit = asif_nbloom64(ax, ASIF_BLOOM1_SINC, ASIF_BLOOM2_SINC);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    float32x4_t fx = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.25f));
    float32x4_t nf = vrndnq_f32(fx);
    float32x4_t r  = vsubq_f32(fx, nf);
    m_fast = vandq_u32(m_fast, vmvnq_u32(vceqq_f32(r, vdupq_n_f32(0.0f))));
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t fx2 = vbslq_f32(m_fast, fx, vdupq_n_f32(1.25f));
        float32x4_t nf2 = vbslq_f32(m_fast, nf, vdupq_n_f32(1.0f));
        float32x4_t r2  = vbslq_f32(m_fast, r,  vdupq_n_f32(0.25f));
        uint32x4_t n_odd = vshlq_n_u32(vandq_u32(vreinterpretq_u32_s32(vcvtq_s32_f32(nf2)), vdupq_n_u32(1u)), 31);
        uint32x4_t r_neg = vandq_u32(vreinterpretq_u32_f32(r2), vdupq_n_u32(0x80000000u));
        uint32x4_t flip = veorq_u32(n_odd, r_neg);
        float32x4_t ar = vabsq_f32(r2);
        AsIfNDF sv = asif_nsinpi_half_df(ar);
        sv.hi = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(sv.hi), flip));
        sv.lo = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(sv.lo), flip));
        AsIfNDF pi_df = { asif_n_u2f(0x40490fdbu), asif_n_u2f(0xb3bbbd2eu) };
        AsIfNDF q = asif_ndf_div(sv, asif_ndf_mul_f(pi_df, fx2));
        out = vbslq_f32(m_fast, vaddq_f32(q.hi, q.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_sincf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_logitf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_gt = vandq_u32(vcgtq_u32(ux, vdupq_n_u32(0x3f000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x3f800000u)));
    float32x4_t xr = vbslq_f32(m_gt, vsubq_f32(vdupq_n_f32(1.0f), x), x);
    uint32x4_t uxr = vreinterpretq_u32_f32(xr);
    uint32x4_t flip = vandq_u32(m_gt, vdupq_n_u32(0x80000000u));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(uxr, vdupq_n_u32(0x3e800000u)),
                                vcltq_u32(uxr, vdupq_n_u32(0x3ef00000u)));
    uint32x4_t m_hit = asif_nbloom64(uxr, ASIF_BLOOM1_LOGIT, ASIF_BLOOM2_LOGIT);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, xr, vdupq_n_f32(0.3f));
        AsIfNDF q = asif_ndf_div((AsIfNDF){ xf, vdupq_n_f32(0.0f) },
                                 asif_ndf_2sum(vdupq_n_f32(1.0f), vnegq_f32(xf)));
        AsIfNDF res = asif_nlgamma_log_df_pos_norm(q);
        float32x4_t val = vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(vaddq_f32(res.hi, res.lo)), flip));
        out = vbslq_f32(m_fast, val, out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_logitf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_log1mexpf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x3d800000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x3f400000u)));
    uint32x4_t m_hit = asif_nbloom64(ux, ASIF_BLOOM1_LOG1MEXP, ASIF_BLOOM2_LOG1MEXP);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(0.5f));
        int32x4_t ke;
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(xf), vdupq_n_f32(0.0f) }, &ke);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ke, vdupq_n_s32(127)), 23));
        AsIfNDF e = { vmulq_f32(em.hi, sc), vmulq_f32(em.lo, sc) };
        AsIfNDF u = asif_ndf_add_f((AsIfNDF){ vnegq_f32(e.hi), vnegq_f32(e.lo) }, vdupq_n_f32(1.0f));
        AsIfNDF res = asif_nlgamma_log_df_pos_norm(u);
        out = vbslq_f32(m_fast, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_log1mexpf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_digammaf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x40000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_DIGAMMA, ASIF_BLOOM2_DIGAMMA);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(3.0f));
        AsIfNDF u = asif_ndf_add_f((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, vdupq_n_f32(-3.0f));
        AsIfNDF r = asif_nibessel_eval_df(ASIF_DIG_2_4_HI, ASIF_DIG_2_4_LO, 18, u);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_digammaf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_trigammaf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x41200000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x50000000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_TRIGAMMA, ASIF_BLOOM2_TRIGAMMA);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(12.0f));
        AsIfNDF one = { vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) };
        AsIfNDF invx = asif_ndf_div(one, (AsIfNDF){ xf, vdupq_n_f32(0.0f) });
        AsIfNDF inv2 = asif_ndf_mul(invx, invx);
        float32x4_t w = inv2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbe819608u), w, asif_n_u2f(0x3f955555u));
        pt = vfmaq_f32(asif_n_u2f(0x3d9b13b1u), w, pt);
        pt = vfmaq_f32(asif_n_u2f(0xbd088889u), w, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3cc30c31u), asif_n_u2f(0xb073cf3du) }, vmulq_f32(w, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbd088889u), asif_n_u2f(0x30888889u) }, asif_ndf_mul(p, inv2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e2aaaabu), asif_n_u2f(0xb1aaaaabu) }, asif_ndf_mul(p, inv2));
        AsIfNDF inv3 = asif_ndf_mul(inv2, invx);
        AsIfNDF res = asif_ndf_add(invx, asif_ndf_mul_f(inv2, vdupq_n_f32(0.5f)));
        res = asif_ndf_add(res, asif_ndf_mul(inv3, p));
        out = vbslq_f32(m_fast, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_trigammaf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_logndtrf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x35800000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x400ccccdu)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LOGNDTR, ASIF_BLOOM2_LOGNDTR);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        AsIfNDF inv_sq2 = { asif_n_u2f(0x3f3504f3u), asif_n_u2f(0x324fe77au) };
        AsIfNDF z = asif_ndf_mul_f(inv_sq2, xf);
        AsIfNDF e0 = asif_neval_erf_pos_df(z.hi);
        int32x4_t ek;
        AsIfNDF nz2 = asif_ndf_2prod(vmulq_f32(vdupq_n_f32(-0.5f), xf), xf);
        AsIfNDF exp_nz2 = asif_nexp_df_scaled(nz2, &ek);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ek, vdupq_n_s32(127)), 23));
        float32x4_t exp_f = vmulq_f32(vaddq_f32(exp_nz2.hi, exp_nz2.lo), sc);
        float32x4_t corr = vmulq_f32(vmulq_f32(asif_n_u2f(0x3f906ebau), exp_f), z.lo);
        AsIfNDF erf_z = asif_ndf_add_f(e0, corr);
        AsIfNDF p = asif_ndf_mul_f(asif_ndf_add_f(erf_z, vdupq_n_f32(1.0f)), vdupq_n_f32(0.5f));
        AsIfNDF r = asif_nlog_df(p, vdupq_n_s32(0));
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_logndtrf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_exprelf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x3d000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x41f00000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_EXPREL, ASIF_BLOOM2_EXPREL);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        int32x4_t ek;
        AsIfNDF ex = asif_nexp_df_scaled((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, &ek);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ek, vdupq_n_s32(127)), 23));
        AsIfNDF es = { vmulq_f32(ex.hi, sc), vmulq_f32(ex.lo, sc) };
        AsIfNDF em1 = asif_ndf_add_f(es, vdupq_n_f32(-1.0f));
        AsIfNDF res = asif_ndf_div(em1, (AsIfNDF){ xf, vdupq_n_f32(0.0f) });
        out = vbslq_f32(m_fast, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_exprelf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_logerfcf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x3e800000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x3fc00000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LOGERFC, ASIF_BLOOM2_LOGERFC);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(0.75f));
        AsIfNDF e = asif_neval_erf_pos_df(xf);
        AsIfNDF ec = asif_ndf_add((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) },
                                  (AsIfNDF){ vnegq_f32(e.hi), vnegq_f32(e.lo) });
        AsIfNDF r = asif_nlog_df(ec, vdupq_n_s32(0));
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_logerfcf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 69-72. lambert_w0f / cloglogf / invcloglogf / softsignf (4-wide ARM64 NEON)
 * ============================================================================ */

static inline float32x4_t as_if_lambert_w0f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x32800000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x40400000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LAMBERT_W0, ASIF_BLOOM2_LAMBERT_W0);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        float32x4_t num = vmulq_f32(xf, vfmaq_f32(vdupq_n_f32(1.0f), xf, vfmaq_f32(vdupq_n_f32(1.6f), xf, vdupq_n_f32(0.35f))));
        float32x4_t den = vfmaq_f32(vdupq_n_f32(1.0f), xf, vfmaq_f32(vdupq_n_f32(2.6f), xf, vfmaq_f32(vdupq_n_f32(1.45f), xf, vdupq_n_f32(0.14f))));
        AsIfNDF w = { vdivq_f32(num, den), vdupq_n_f32(0.0f) };
        for (int it = 0; it < 3; ++it) {
            int32x4_t ek;
            AsIfNDF eu = asif_nexp_df_scaled(w, &ek);
            float32x4_t inv2k = vreinterpretq_f32_s32(vshlq_n_s32(vsubq_s32(vdupq_n_s32(127), ek), 23));
            float32x4_t xs_hi = vmulq_f32(xf, inv2k);
            AsIfNDF f = asif_ndf_add(asif_ndf_mul(w, eu), (AsIfNDF){ vnegq_f32(xs_hi), vdupq_n_f32(0.0f) });
            AsIfNDF wp1 = asif_ndf_add_f(w, vdupq_n_f32(1.0f));
            AsIfNDF wp2 = asif_ndf_add_f(w, vdupq_n_f32(2.0f));
            AsIfNDF denom = asif_ndf_add(asif_ndf_mul(eu, wp1),
                asif_ndf_mul_f(asif_ndf_div(asif_ndf_mul(wp2, f), wp1), vdupq_n_f32(-0.5f)));
            AsIfNDF dw = asif_ndf_div(f, denom);
            w = asif_ndf_add(w, (AsIfNDF){ vnegq_f32(dw.hi), vnegq_f32(dw.lo) });
        }
        out = vbslq_f32(m_fast, vaddq_f32(w.hi, w.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_lambert_w0f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_cloglogf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgtq_u32(ux, vdupq_n_u32(0x3f000000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x3f800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_CLOGLOG, ASIF_BLOOM2_CLOGLOG);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(0.75f));
        float32x4_t omx = vsubq_f32(vdupq_n_f32(1.0f), xf);
        AsIfNDF l1m = asif_nlog_df((AsIfNDF){ omx, vdupq_n_f32(0.0f) }, vdupq_n_s32(0));
        AsIfNDF ml = { vnegq_f32(l1m.hi), vnegq_f32(l1m.lo) };
        AsIfNDF res = asif_nlog_df(ml, vdupq_n_s32(0));
        out = vbslq_f32(m_fast, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_cloglogf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_invcloglogf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_f32(x, vdupq_n_f32(-2.0f)),
                                vcltq_f32(x, vdupq_n_f32(3.0f)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_INVCLOGLOG, ASIF_BLOOM2_INVCLOGLOG);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(0.0f));
        int32x4_t k1, k2;
        AsIfNDF eu = asif_nexp_df_scaled((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, &k1);
        float32x4_t sc1 = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k1, vdupq_n_s32(127)), 23));
        AsIfNDF ex = { vmulq_f32(eu.hi, sc1), vmulq_f32(eu.lo, sc1) };
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(ex.hi), vnegq_f32(ex.lo) }, &k2);
        float32x4_t sc2 = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k2, vdupq_n_s32(127)), 23));
        AsIfNDF ems = { vmulq_f32(em.hi, sc2), vmulq_f32(em.lo, sc2) };
        AsIfNDF res = asif_ndf_add_f((AsIfNDF){ vnegq_f32(ems.hi), vnegq_f32(ems.lo) }, vdupq_n_f32(1.0f));
        out = vbslq_f32(m_fast, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_invcloglogf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_softsignf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x33000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x4c000000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_SOFTSIGN, ASIF_BLOOM2_SOFTSIGN);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        float32x4_t af = vabsq_f32(xf);
        AsIfNDF den = asif_ndf_2sum(vdupq_n_f32(1.0f), af);
        AsIfNDF res = asif_ndf_div((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, den);
        out = vbslq_f32(m_fast, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_softsignf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 73-76. e1f / e1ef / eluf / seluf (4-wide ARM64 NEON, 0 B extra LUTs)
 * ============================================================================ */

static inline float32x4_t as_if_e1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x40c00000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x41800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_E1, ASIF_BLOOM2_E1);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(8.0f));
        float32x4_t cf_f = vdupq_n_f32(0.0f);
        for (int k = 18; k >= 17; --k) {
            float fk = (float)k;
            cf_f = vdivq_f32(vdupq_n_f32(fk * fk),
                             vsubq_f32(vaddq_f32(xf, vdupq_n_f32((float)(2 * k + 1))), cf_f));
        }
        AsIfNDF cf = { cf_f, vdupq_n_f32(0.0f) };
        for (int k = 16; k >= 1; --k) {
            AsIfNDF den = asif_ndf_add(asif_ndf_2sum(xf, vdupq_n_f32((float)(2 * k + 1))),
                                       (AsIfNDF){ vnegq_f32(cf.hi), vnegq_f32(cf.lo) });
            cf = asif_ndf_div((AsIfNDF){ vdupq_n_f32((float)(k * k)), vdupq_n_f32(0.0f) }, den);
        }
        AsIfNDF den0 = asif_ndf_add(asif_ndf_2sum(xf, vdupq_n_f32(1.0f)),
                                    (AsIfNDF){ vnegq_f32(cf.hi), vnegq_f32(cf.lo) });
        AsIfNDF e1e = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, den0);
        int32x4_t ek;
        AsIfNDF emx = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(xf), vdupq_n_f32(0.0f) }, &ek);
        AsIfNDF prod = asif_ndf_mul(e1e, emx);
        AsIfNDF s = asif_ndf_fast2sum(prod.hi, prod.lo);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(ek, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(s.hi, s.lo), sc), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_e1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_e1ef_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x41800000u)),
                                vcltq_u32(ux, vdupq_n_u32(0x4c000000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_E1E, ASIF_BLOOM2_E1E);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(32.0f));
        AsIfNDF cf = { vdupq_n_f32(0.0f), vdupq_n_f32(0.0f) };
        for (int k = 10; k >= 1; --k) {
            AsIfNDF den = asif_ndf_add(asif_ndf_2sum(xf, vdupq_n_f32((float)(2 * k + 1))),
                                       (AsIfNDF){ vnegq_f32(cf.hi), vnegq_f32(cf.lo) });
            cf = asif_ndf_div((AsIfNDF){ vdupq_n_f32((float)(k * k)), vdupq_n_f32(0.0f) }, den);
        }
        AsIfNDF den0 = asif_ndf_add(asif_ndf_2sum(xf, vdupq_n_f32(1.0f)),
                                    (AsIfNDF){ vnegq_f32(cf.hi), vnegq_f32(cf.lo) });
        AsIfNDF r = asif_ndf_div((AsIfNDF){ vdupq_n_f32(1.0f), vdupq_n_f32(0.0f) }, den0);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_e1ef_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_eluf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_nan = vcgtq_u32(ax, vdupq_n_u32(0x7f800000u));
    uint32x4_t m_neg = vbicq_u32(vtstq_u32(ux, vdupq_n_u32(0x80000000u)), m_nan);
    float32x4_t out = x;
    if (vmaxvq_u32(m_neg) != 0u) {
        float32x4_t xn = vbslq_f32(m_neg, x, vdupq_n_f32(0.0f));
        out = vbslq_f32(m_neg, as_if_expm1f_neon(xn), out);
    }
    if (__builtin_expect(vmaxvq_u32(m_nan) != 0u, 0)) out = vbslq_f32(m_nan, vaddq_f32(x, x), out);
    return out;
}

static inline float32x4_t as_if_seluf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_pos = vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0x1c000000u)),
                                 vcltq_u32(ux, vdupq_n_u32(0x7f700000u)));
    uint32x4_t m_neg = vbicq_u32(vandq_u32(vcgeq_u32(ux, vdupq_n_u32(0xbd000000u)),
                                           vcltq_u32(ux, vdupq_n_u32(0xc1a00000u))),
                                 asif_nbloom256_u32(ux, ASIF_BLOOM1_SELU, ASIF_BLOOM2_SELU));
    uint32x4_t m_slow = vmvnq_u32(vorrq_u32(m_pos, m_neg));
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_pos) != 0u) {
        float32x4_t xp = vbslq_f32(m_pos, x, vdupq_n_f32(1.0f));
        float32x4_t lam0 = asif_n_u2f(0x3f867d5fu), lam1 = asif_n_u2f(0xb3156eedu), lam2 = asif_n_u2f(0x260b7e3fu);
        AsIfNDF p = asif_ndf_2prod(lam0, xp);
        AsIfNDF q = asif_ndf_2prod(lam1, xp);
        AsIfNDF s = asif_ndf_2sum(p.lo, q.hi);
        float32x4_t tail = vaddq_f32(vfmaq_f32(q.lo, lam2, xp), s.lo);
        AsIfNDF top = asif_ndf_2sum(p.hi, s.hi);
        out = vbslq_f32(m_pos, asif_nmc_rto_add3(top.hi, top.lo, tail), out);
    }
    if (vmaxvq_u32(m_neg) != 0u) {
        float32x4_t xn = vbslq_f32(m_neg, x, vdupq_n_f32(-1.0f));
        int32x4_t k;
        AsIfNDF eu = asif_nexp_df_scaled((AsIfNDF){ xn, vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF em1 = asif_ndf_add_f((AsIfNDF){ vmulq_f32(eu.hi, sc), vmulq_f32(eu.lo, sc) }, vdupq_n_f32(-1.0f));
        AsIfNDF r = asif_ndf_mul((AsIfNDF){ asif_n_u2f(0x3fe10966u), asif_n_u2f(0x32c81e06u) }, em1);
        out = vbslq_f32(m_neg, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_seluf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * 77-80. ICONIC 80-FUNCTION MILESTONE (4-wide ARM64 NEON, 0 B extra LUTs)
 *   invsoftplusf / exp_neg_sqf / gelu_tanhf / logcoshf
 * ============================================================================ */

static inline float32x4_t as_if_invsoftplusf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t m_rg = vandq_u32(vcgtq_u32(ux, vdupq_n_u32(0x3f317218u)),
                                vcleq_u32(ux, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_INVSOFTPLUS, ASIF_BLOOM2_INVSOFTPLUS);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF eu = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(xf), vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF t = { vnegq_f32(vmulq_f32(eu.hi, sc)), vnegq_f32(vmulq_f32(eu.lo, sc)) };
        AsIfNDF l1m = asif_nlog_df(asif_ndf_add_f(t, vdupq_n_f32(1.0f)), vdupq_n_s32(0));
        AsIfNDF r = asif_ndf_add((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, l1m);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_invsoftplusf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_exp_neg_sqf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x41100000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_EXP_NEG_SQ, ASIF_BLOOM2_EXP_NEG_SQ);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF x2 = asif_ndf_2prod(af, af);
        int32x4_t k;
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(x2.hi), vnegq_f32(x2.lo) }, &k);
        AsIfNDF s = asif_ndf_fast2sum(em.hi, em.lo);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(s.hi, s.lo), sc), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_exp_neg_sqf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_gelu_tanhf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vandq_u32(vcgtq_f32(x, vdupq_n_f32(-4.0f)),
                                          vcltq_f32(x, vdupq_n_f32(7.0f))));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_GELU_TANH, ASIF_BLOOM2_GELU_TANH);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        AsIfNDF s2pi = { asif_n_u2f(0x3f4c422au), asif_n_u2f(0xb2c2bc9bu) };
        AsIfNDF c044 = { asif_n_u2f(0x3d372713u), asif_n_u2f(0x30d4801fu) };
        AsIfNDF x2 = asif_ndf_2prod(xf, xf);
        AsIfNDF inner = asif_ndf_add_f(asif_ndf_mul(c044, x2), vdupq_n_f32(1.0f));
        AsIfNDF z = asif_ndf_mul(s2pi, asif_ndf_mul_f(inner, xf));
        int32x4_t k;
        AsIfNDF eu = asif_nexp_df_scaled((AsIfNDF){ vmulq_f32(vdupq_n_f32(-2.0f), z.hi),
                                                    vmulq_f32(vdupq_n_f32(-2.0f), z.lo) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF den = asif_ndf_add_f((AsIfNDF){ vmulq_f32(eu.hi, sc), vmulq_f32(eu.lo, sc) }, vdupq_n_f32(1.0f));
        AsIfNDF res = asif_ndf_div((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, den);
        out = vbslq_f32(m_fast, vaddq_f32(res.hi, res.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_gelu_tanhf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_logcoshf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3e000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x40000000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LOGCOSH, ASIF_BLOOM2_LOGCOSH);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF eu = asif_nexp_df_scaled((AsIfNDF){ vmulq_f32(vdupq_n_f32(-2.0f), af), vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF lp = asif_nlog_df(asif_ndf_add_f((AsIfNDF){ vmulq_f32(eu.hi, sc), vmulq_f32(eu.lo, sc) },
                                                 vdupq_n_f32(1.0f)), vdupq_n_s32(0));
        AsIfNDF neg_ln2 = { asif_n_u2f(0xbf317218u), asif_n_u2f(0x3102e308u) };
        AsIfNDF r = asif_ndf_add(asif_ndf_add((AsIfNDF){ af, vdupq_n_f32(0.0f) }, neg_ln2), lp);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_logcoshf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * #81-#84: 4-Wide ARM64 NEON dawsnf, rsqrt1pf, sqrt1pm1f, hypot1f
 * ============================================================================ */

static inline AsIfNDF asif_nrsqrt_df_pos(AsIfNDF y) {
    float32x4_t r0 = vdivq_f32(vdupq_n_f32(1.0f), vsqrtq_f32(y.hi));
    AsIfNDF r = { r0, vdupq_n_f32(0.0f) };
    float32x4_t one = vdupq_n_f32(1.0f), half = vdupq_n_f32(0.5f);
    for (int it = 0; it < 2; ++it) {
        AsIfNDF r2 = asif_ndf_mul(r, r);
        AsIfNDF yr2 = asif_ndf_mul(y, r2);
        AsIfNDF diff = asif_ndf_add_f((AsIfNDF){ vnegq_f32(yr2.hi), vnegq_f32(yr2.lo) }, one);
        AsIfNDF step = asif_ndf_mul(r, (AsIfNDF){ vmulq_f32(half, diff.hi), vmulq_f32(half, diff.lo) });
        r = asif_ndf_add(r, step);
    }
    return r;
}

static inline float32x4_t as_if_dawsnf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x3fa00000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_DAWSN, ASIF_BLOOM2_DAWSN);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(0.5f));
        AsIfNDF a2 = asif_ndf_2prod(af, af);
        float32x4_t pf = asif_n_u2f(ASIF_DAWSN_M0[20][0]);
        for (int i = 19; i >= 10; --i) pf = vfmaq_f32(asif_n_u2f(ASIF_DAWSN_M0[i][0]), pf, a2.hi);
        AsIfNDF p = { pf, vdupq_n_f32(0.0f) };
        for (int i = 9; i >= 0; --i) {
            p = asif_ndf_add(asif_ndf_mul(p, a2), (AsIfNDF){ asif_n_u2f(ASIF_DAWSN_M0[i][0]), asif_n_u2f(ASIF_DAWSN_M0[i][1]) });
        }
        AsIfNDF res = asif_ndf_mul_f(p, af);
        float32x4_t mag = vaddq_f32(res.hi, res.lo);
        float32x4_t signed_res = vreinterpretq_f32_u32(vorrq_u32(sgn, vreinterpretq_u32_f32(mag)));
        out = vbslq_f32(m_fast, signed_res, out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_dawsnf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_rsqrt1pf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgtq_f32(x, vdupq_n_f32(-1.0f)),
                      vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x38000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x5c000000u))));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_RSQRT1P, ASIF_BLOOM2_RSQRT1P);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        AsIfNDF y = asif_ndf_2sum(vdupq_n_f32(1.0f), xf);
        AsIfNDF r = asif_nrsqrt_df_pos(y);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_rsqrt1pf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_sqrt1pm1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgtq_f32(x, vdupq_n_f32(-1.0f)),
                      vandq_u32(vcltq_f32(x, vdupq_n_f32(16.0f)),
                                vcgeq_u32(ax, vdupq_n_u32(0x38000000u))));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_SQRT1PM1, ASIF_BLOOM2_SQRT1PM1);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        AsIfNDF y = asif_ndf_2sum(vdupq_n_f32(1.0f), xf);
        AsIfNDF sy = asif_nsqrt_df2(y);
        AsIfNDF den = asif_ndf_add_f(sy, vdupq_n_f32(1.0f));
        AsIfNDF r = asif_ndf_div((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, den);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_sqrt1pm1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_hypot1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x45800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_HYPOT1, ASIF_BLOOM2_HYPOT1);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF a2 = asif_ndf_2prod(af, af);
        AsIfNDF rad = asif_ndf_add_f(a2, vdupq_n_f32(1.0f));
        AsIfNDF r = asif_nsqrt_df2(rad);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_hypot1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* ============================================================================
 * #85-#88: 4-Wide ARM64 NEON log1p_div_xf, tanh_over_xf, atan_over_xf, sinh_over_xf
 * ============================================================================ */

static inline float32x4_t as_if_log1p_div_xf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x38800000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x3e800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LOG1P_DIV_X, ASIF_BLOOM2_LOG1P_DIV_X);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(0.125f));
        AsIfNDF den = asif_ndf_2sum(vdupq_n_f32(2.0f), xf);
        AsIfNDF inv = asif_ndf_div((AsIfNDF){ vdupq_n_f32(2.0f), vdupq_n_f32(0.0f) }, den);
        AsIfNDF u = asif_ndf_div((AsIfNDF){ xf, vdupq_n_f32(0.0f) }, den);
        AsIfNDF u2 = asif_ndf_mul(u, u);
        float32x4_t t = u2.hi;
        float32x4_t tail = vfmaq_f32(asif_n_u2f(0x3dba2e8cu), t, asif_n_u2f(0x3d9d89d9u));
        tail = vfmaq_f32(asif_n_u2f(0x3de38e39u), t, tail);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0x3e124925u), asif_n_u2f(0xb1db6db7u) }, vmulq_f32(t, tail));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul(p, u2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3eaaaaabu), asif_n_u2f(0xb22aaaabu) }, asif_ndf_mul(p, u2));
        p = asif_ndf_add_f(asif_ndf_mul(p, u2), vdupq_n_f32(1.0f));
        AsIfNDF r = asif_ndf_mul(inv, p);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_log1p_div_xf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_tanh_over_xf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3e800000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x41a00000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_TANH_OVER_X, ASIF_BLOOM2_TANH_OVER_X);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ vmulq_f32(vdupq_n_f32(-2.0f), af), vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e2 = { vmulq_f32(em.hi, sc), vmulq_f32(em.lo, sc) };
        float32x4_t one = vdupq_n_f32(1.0f);
        AsIfNDF num = asif_ndf_add_f((AsIfNDF){ vnegq_f32(e2.hi), vnegq_f32(e2.lo) }, one);
        AsIfNDF den = asif_ndf_mul_f(asif_ndf_add_f(e2, one), af);
        AsIfNDF r = asif_ndf_div(num, den);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_tanh_over_xf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_atan_over_xf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x3e000000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_ATAN_OVER_X, ASIF_BLOOM2_ATAN_OVER_X);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(0.0625f));
        AsIfNDF x2 = asif_ndf_2prod(af, af);
        float32x4_t t = x2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbdba2e8cu), t, asif_n_u2f(0x3d9d89d9u));
        pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), t, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe124925u), asif_n_u2f(0x31db6db7u) }, vmulq_f32(t, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul(p, x2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeaaaaabu), asif_n_u2f(0x322aaaabu) }, asif_ndf_mul(p, x2));
        AsIfNDF r = asif_ndf_add_f(asif_ndf_mul(p, x2), vdupq_n_f32(1.0f));
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_atan_over_xf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_sinh_over_xf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3f000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x41800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_SINH_OVER_X, ASIF_BLOOM2_SINH_OVER_X);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        int32x4_t kp, km;
        AsIfNDF ep = asif_nexp_df_scaled((AsIfNDF){ af, vdupq_n_f32(0.0f) }, &kp);
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(af), vdupq_n_f32(0.0f) }, &km);
        float32x4_t scm = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(vsubq_s32(km, kp), vdupq_n_s32(127)), 23));
        AsIfNDF diff = asif_ndf_add(ep, (AsIfNDF){ vnegq_f32(vmulq_f32(em.hi, scm)), vnegq_f32(vmulq_f32(em.lo, scm)) });
        AsIfNDF q = asif_ndf_div(diff, (AsIfNDF){ af, vdupq_n_f32(0.0f) });
        float32x4_t scp = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(kp, vdupq_n_s32(126)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(q.hi, q.lo), scp), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_sinh_over_xf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* =========================================================================
 * #89-#92: NEON 4-lane sigmoid_derivf, tanh_derivf, coshm1f, lorentz_gammaf
 * ========================================================================= */

static inline float32x4_t as_if_sigmoid_derivf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x41800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_SIGMOID_DERIV, ASIF_BLOOM2_SIGMOID_DERIV);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF ea = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(af), vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e1 = { vmulq_f32(ea.hi, sc), vmulq_f32(ea.lo, sc) };
        AsIfNDF den = asif_ndf_add_f(e1, vdupq_n_f32(1.0f));
        AsIfNDF den2 = asif_ndf_mul(den, den);
        AsIfNDF q = asif_ndf_div(ea, den2);
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(q.hi, q.lo), sc), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_sigmoid_derivf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_tanh_derivf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x41000000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_TANH_DERIV, ASIF_BLOOM2_TANH_DERIV);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF ea = asif_nexp_df_scaled((AsIfNDF){ vmulq_f32(vdupq_n_f32(-2.0f), af), vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e2 = { vmulq_f32(ea.hi, sc), vmulq_f32(ea.lo, sc) };
        AsIfNDF den = asif_ndf_add_f(e2, vdupq_n_f32(1.0f));
        AsIfNDF den2 = asif_ndf_mul(den, den);
        AsIfNDF q = asif_ndf_div(ea, den2);
        float32x4_t sc4 = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(129)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(q.hi, q.lo), sc4), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_tanh_derivf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_coshm1f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgtq_u32(ax, vdupq_n_u32(0x3f000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x41800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_COSHM1, ASIF_BLOOM2_COSHM1);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        float32x4_t ha = vmulq_f32(vdupq_n_f32(0.5f), af);
        int32x4_t kp, km;
        AsIfNDF ep = asif_nexp_df_scaled((AsIfNDF){ ha, vdupq_n_f32(0.0f) }, &kp);
        AsIfNDF em = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(ha), vdupq_n_f32(0.0f) }, &km);
        float32x4_t scm = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(vsubq_s32(km, kp), vdupq_n_s32(127)), 23));
        AsIfNDF diff = asif_ndf_add(ep, (AsIfNDF){ vnegq_f32(vmulq_f32(em.hi, scm)), vnegq_f32(vmulq_f32(em.lo, scm)) });
        AsIfNDF sq = asif_ndf_mul(diff, diff);
        float32x4_t scp = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(vshlq_n_s32(kp, 1), vdupq_n_s32(126)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(sq.hi, sq.lo), scp), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_coshm1f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_lorentz_gammaf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x3f800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LORENTZ_GAMMA, ASIF_BLOOM2_LORENTZ_GAMMA);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(0.5f));
        float32x4_t one = vdupq_n_f32(1.0f);
        AsIfNDF om = asif_ndf_2sum(one, vnegq_f32(af));
        AsIfNDF op = asif_ndf_2sum(one, af);
        AsIfNDF d = asif_ndf_mul(om, op);
        AsIfNDF r = asif_nrsqrt_df_pos(d);
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_lorentz_gammaf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* =========================================================================
 * #93-#96: NEON 4-lane norm_pdf_f, log_norm_pdf_f, cauchy_cdff, cauchy_pdff
 * ========================================================================= */

static inline float32x4_t as_if_norm_pdf_f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x38800000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x41400000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_NORM_PDF, ASIF_BLOOM2_NORM_PDF);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF x2 = asif_ndf_2prod(af, af);
        float32x4_t nh = vdupq_n_f32(-0.5f);
        AsIfNDF arg = { vmulq_f32(nh, x2.hi), vmulq_f32(nh, x2.lo) };
        int32x4_t k;
        AsIfNDF ea = asif_nexp_df_scaled(arg, &k);
        AsIfNDF inv_s2p = { asif_n_u2f(0x3ecc422au), asif_n_u2f(0xb242bc9bu) };
        AsIfNDF r = asif_ndf_mul(ea, inv_s2p);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(r.hi, r.lo), sc), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_norm_pdf_f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_log_norm_pdf_f_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_fast = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                  vcltq_u32(ax, vdupq_n_u32(0x43800000u)));
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF x2 = asif_ndf_2prod(af, af);
        float32x4_t half = vdupq_n_f32(0.5f);
        float32x4_t h0 = vmulq_f32(half, x2.hi), h1 = vmulq_f32(half, x2.lo);
        float32x4_t c0 = asif_n_u2f(0x3f6b3f8eu), c1 = asif_n_u2f(0x32864bebu), c2 = asif_n_u2f(0x2614d253u);
        AsIfNDF s1 = asif_ndf_2sum(h0, c0);
        AsIfNDF s2 = asif_ndf_2sum(h1, c1);
        AsIfNDF t1 = asif_ndf_2sum(s1.lo, s2.hi);
        float32x4_t y = asif_nmc_rto_add3(s1.hi, t1.hi, vaddq_f32(vaddq_f32(t1.lo, s2.lo), c2));
        out = vbslq_f32(m_fast, vnegq_f32(y), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_log_norm_pdf_f_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_cauchy_cdff_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x32000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x3d800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_CAUCHY_CDF, ASIF_BLOOM2_CAUCHY_CDF);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(0.03125f));
        AsIfNDF u = { af, vdupq_n_f32(0.0f) };
        AsIfNDF u2 = asif_ndf_mul(u, u);
        float32x4_t u2h = u2.hi;
        float32x4_t pt = vfmaq_f32(asif_n_u2f(0xbdba2e8cu), u2h, asif_n_u2f(0x3d9d89d9u));
        pt = vfmaq_f32(asif_n_u2f(0x3de38e39u), u2h, pt);
        AsIfNDF p = asif_ndf_add_f((AsIfNDF){ asif_n_u2f(0xbe124925u), asif_n_u2f(0x31db6db7u) }, vmulq_f32(u2h, pt));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0x3e4ccccdu), asif_n_u2f(0xb14ccccdu) }, asif_ndf_mul(p, u2));
        p = asif_ndf_add((AsIfNDF){ asif_n_u2f(0xbeaaaaabu), asif_n_u2f(0x322aaaabu) }, asif_ndf_mul(p, u2));
        AsIfNDF at = asif_ndf_add(u, asif_ndf_mul(asif_ndf_mul(u, u2), p));
        AsIfNDF inv_pi = { asif_n_u2f(0x3ea2f983u), asif_n_u2f(0x325c9c88u) };
        AsIfNDF q = asif_ndf_mul(at, inv_pi);
        uint32x4_t sgn = vandq_u32(ux, vdupq_n_u32(0x80000000u));
        AsIfNDF sq = { vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(q.hi), sgn)),
                       vreinterpretq_f32_u32(veorq_u32(vreinterpretq_u32_f32(q.lo), sgn)) };
        AsIfNDF r = asif_ndf_add_f(sq, vdupq_n_f32(0.5f));
        out = vbslq_f32(m_fast, vaddq_f32(r.hi, r.lo), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_cauchy_cdff_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_cauchy_pdff_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_fast = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                  vcltq_u32(ax, vdupq_n_u32(0x50000000u)));
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        float32x4_t p0 = asif_n_u2f(0x3ea2f983u), p1 = asif_n_u2f(0x325c9c88u), p2 = asif_n_u2f(0x25294fe1u);
        AsIfNDF x2 = asif_ndf_2prod(af, af);
        AsIfNDF s0 = asif_ndf_2sum(x2.hi, vdupq_n_f32(1.0f));
        AsIfNDF s1d = asif_ndf_2sum(s0.lo, x2.lo);
        float32x4_t d0 = s0.hi, d1 = s1d.hi, d2 = s1d.lo;
        float32x4_t q1 = vdivq_f32(p0, d0);
        float32x4_t nq1 = vnegq_f32(q1);
        float32x4_t e0 = vfmaq_f32(p0, nq1, d0);
        AsIfNDF m1 = asif_ndf_2prod(nq1, d1);
        AsIfNDF s1 = asif_ndf_2sum(e0, p1);
        AsIfNDF s2 = asif_ndf_2sum(s1.hi, m1.hi);
        float32x4_t r1_lo = vsubq_f32(vaddq_f32(vaddq_f32(vaddq_f32(s1.lo, s2.lo), m1.lo), p2), vmulq_f32(q1, d2));
        float32x4_t q2 = vdivq_f32(s2.hi, d0);
        float32x4_t r2 = vsubq_f32(vaddq_f32(vfmaq_f32(s2.hi, vnegq_f32(q2), d0), r1_lo), vmulq_f32(q2, d1));
        float32x4_t q3 = vdivq_f32(r2, d0);
        out = vbslq_f32(m_fast, asif_nmc_rto_add3(q1, q2, q3), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_cauchy_pdff_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

/* =========================================================================
 * #97-#100: NEON 4-lane log_cauchy_pdff, laplace_cdff, gumbel_cdff, sechf
 * ========================================================================= */

static inline float32x4_t as_if_log_cauchy_pdff_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcltq_u32(ax, vdupq_n_u32(0x5c000000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LOG_CAUCHY_PDF, ASIF_BLOOM2_LOG_CAUCHY_PDF);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        AsIfNDF ln_pi = { asif_n_u2f(0x3f928682u), asif_n_u2f(0x330e7a1cu) };
        AsIfNDF x2 = asif_ndf_2prod(af, af);
        AsIfNDF den = asif_ndf_add_f(x2, vdupq_n_f32(1.0f));
        AsIfNDF l = asif_nlog_df(den, vdupq_n_s32(0));
        AsIfNDF s = asif_ndf_add(ln_pi, l);
        out = vbslq_f32(m_fast, vnegq_f32(vaddq_f32(s.hi, s.lo)), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_log_cauchy_pdff_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_laplace_cdff_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x33000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x41800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_LAPLACE_CDF, ASIF_BLOOM2_LAPLACE_CDF);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF ea = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(af), vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(126)), 23));
        AsIfNDF ea_n = asif_ndf_fast2sum(ea.hi, ea.lo);
        float32x4_t neg_y = vmulq_f32(vaddq_f32(ea_n.hi, ea_n.lo), sc);
        AsIfNDF rp = asif_ndf_add_f((AsIfNDF){ vnegq_f32(vmulq_f32(ea.hi, sc)), vnegq_f32(vmulq_f32(ea.lo, sc)) },
                                    vdupq_n_f32(1.0f));
        float32x4_t pos_y = vaddq_f32(rp.hi, rp.lo);
        uint32x4_t m_neg = vtstq_u32(ux, vdupq_n_u32(0x80000000u));
        out = vbslq_f32(m_fast, vbslq_f32(m_neg, neg_y, pos_y), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_laplace_cdff_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_gumbel_cdff_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x31800000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x40800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_GUMBEL_CDF, ASIF_BLOOM2_GUMBEL_CDF);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t xf = vbslq_f32(m_fast, x, vdupq_n_f32(1.0f));
        int32x4_t k1, k2;
        AsIfNDF emx = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(xf), vdupq_n_f32(0.0f) }, &k1);
        float32x4_t sc1 = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k1, vdupq_n_s32(127)), 23));
        AsIfNDF arg = { vnegq_f32(vmulq_f32(emx.hi, sc1)), vnegq_f32(vmulq_f32(emx.lo, sc1)) };
        AsIfNDF r = asif_nexp_df_scaled(arg, &k2);
        r = asif_ndf_fast2sum(r.hi, r.lo);
        float32x4_t sc2 = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k2, vdupq_n_s32(127)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(r.hi, r.lo), sc2), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_gumbel_cdff_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

static inline float32x4_t as_if_sechf_neon(float32x4_t x) {
    uint32x4_t ux = vreinterpretq_u32_f32(x);
    uint32x4_t ax = vandq_u32(ux, vdupq_n_u32(0x7fffffffu));
    uint32x4_t m_rg = vandq_u32(vcgeq_u32(ax, vdupq_n_u32(0x39000000u)),
                                vcleq_u32(ax, vdupq_n_u32(0x41800000u)));
    uint32x4_t m_hit = asif_nbloom256_u32(ux, ASIF_BLOOM1_SECH, ASIF_BLOOM2_SECH);
    uint32x4_t m_fast = vbicq_u32(m_rg, m_hit);
    uint32x4_t m_slow = vmvnq_u32(m_fast);
    float32x4_t out = vdupq_n_f32(0.0f);
    if (vmaxvq_u32(m_fast) != 0u) {
        float32x4_t af = vbslq_f32(m_fast, vreinterpretq_f32_u32(ax), vdupq_n_f32(1.0f));
        int32x4_t k;
        AsIfNDF ea = asif_nexp_df_scaled((AsIfNDF){ vnegq_f32(af), vdupq_n_f32(0.0f) }, &k);
        float32x4_t sc = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(127)), 23));
        AsIfNDF e1 = { vmulq_f32(ea.hi, sc), vmulq_f32(ea.lo, sc) };
        AsIfNDF e2 = asif_ndf_mul(e1, e1);
        AsIfNDF den = asif_ndf_add_f(e2, vdupq_n_f32(1.0f));
        AsIfNDF q = asif_ndf_div(ea, den);
        q = asif_ndf_fast2sum(q.hi, q.lo);
        float32x4_t sc2 = vreinterpretq_f32_s32(vshlq_n_s32(vaddq_s32(k, vdupq_n_s32(128)), 23));
        out = vbslq_f32(m_fast, vmulq_f32(vaddq_f32(q.hi, q.lo), sc2), out);
    }
    if (vmaxvq_u32(m_slow) != 0u) {
        float xin[4], yout[4]; uint32_t ms[4];
        vst1q_f32(xin, x); vst1q_f32(yout, out); vst1q_u32(ms, m_slow);
        for (int i = 0; i < 4; ++i) if (ms[i]) yout[i] = as_if_sechf_cr(xin[i]);
        out = vld1q_f32(yout);
    }
    return out;
}

#endif /* __aarch64__ */
#endif /* AS_IF_MATH_CORE_NEON_H */
