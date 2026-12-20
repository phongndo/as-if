#ifndef AS_IF_HYPOT_MIDPOINT_H
#define AS_IF_HYPOT_MIDPOINT_H

// RN-even binary32 2D norm via widened squares. Operation-level proof in
// AsIf/Optimizations/HypotMidpoint.lean. Requires IEEE binary32/64, RN-even,
// gradual underflow, correctly rounded sqrt, no reassociation or contraction.
// Status flags and errno are unobserved. Infinity dominates every NaN.
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline uint32_t as_if_mid_word(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static inline float as_if_mid_float(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static inline float as_if_hypotf_midpoint(float x, float y) {
    uint32_t ax = as_if_mid_word(x) & 0x7fffffffu;
    uint32_t ay = as_if_mid_word(y) & 0x7fffffffu;
    if (ax == 0x7f800000u || ay == 0x7f800000u) return INFINITY;
    if (ax > 0x7f800000u || ay > 0x7f800000u) return as_if_mid_float(0x7fc00000u);

    double a = (double)x * x, b = (double)y * y;
    double r = sqrt(a + b);
    uint64_t u;
    memcpy(&u, &r, sizeof u);
    if ((u & 0xfffffffu) == 0) {
        // A rounded difference classifies the exact sum against r*r.
        // The sign only matters at an actual binary32 midpoint.
        double hi = a >= b ? a : b, lo = a >= b ? b : a;
        double d = r * r - hi;
        u += lo > d;
        u -= lo < d;
        memcpy(&r, &u, sizeof r);
    }
    return (float)r;
}

#if defined(__AVX512F__) && defined(__AVX512VL__) && defined(__AVX512DQ__)
#include <immintrin.h>

static inline __m256 as_if_hypotf_midpoint8(__m256 x, __m256 y) {
    __m512d dx = _mm512_cvtps_pd(x), dy = _mm512_cvtps_pd(y);
    __m512d a = _mm512_mul_pd(dx, dx), b = _mm512_mul_pd(dy, dy);
    __m512d r = _mm512_sqrt_pd(_mm512_add_pd(a, b));
    __m512i u = _mm512_castpd_si512(r);
    __mmask8 aligned = _mm512_testn_epi64_mask(u, _mm512_set1_epi64(0xfffffff));
    __mmask8 nan = _mm512_cmp_pd_mask(r, r, _CMP_UNORD_Q);
    if (__builtin_expect((aligned | nan) == 0, 1)) return _mm512_cvtpd_ps(r);

    __m512d hi = _mm512_max_pd(a, b), lo = _mm512_min_pd(a, b);
    __m512d d = _mm512_sub_pd(_mm512_mul_pd(r, r), hi);
    __mmask8 up = _mm512_mask_cmp_pd_mask(aligned, lo, d, _CMP_GT_OQ);
    __mmask8 down = _mm512_mask_cmp_pd_mask(aligned, lo, d, _CMP_LT_OQ);
    __m512i one = _mm512_set1_epi64(1);
    u = _mm512_mask_add_epi64(u, up, u, one);
    u = _mm512_mask_sub_epi64(u, down, u, one);
    __m256 out = _mm512_cvtpd_ps(_mm512_castsi512_pd(u));
    if (nan) {
        const __m256i mask = _mm256_set1_epi32(0x7fffffff);
        const __m256i inf = _mm256_set1_epi32(0x7f800000);
        __m256i ax = _mm256_and_si256(_mm256_castps_si256(x), mask);
        __m256i ay = _mm256_and_si256(_mm256_castps_si256(y), mask);
        __mmask8 any_inf = _mm256_cmpeq_epi32_mask(ax, inf) | _mm256_cmpeq_epi32_mask(ay, inf);
        out = _mm256_mask_mov_ps(out, nan, _mm256_castsi256_ps(_mm256_set1_epi32(0x7fc00000)));
        out = _mm256_mask_mov_ps(out, any_inf, _mm256_castsi256_ps(inf));
    }
    return out;
}
#elif defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>

static inline float32x2_t as_if_hypotf_midpoint2(float32x2_t x, float32x2_t y) {
    float64x2_t dx = vcvt_f64_f32(x), dy = vcvt_f64_f32(y);
    float64x2_t a = vmulq_f64(dx, dx), b = vmulq_f64(dy, dy);
    float64x2_t r = vsqrtq_f64(vaddq_f64(a, b));
    uint64x2_t u = vreinterpretq_u64_f64(r);
    uint64x2_t aligned = vceqzq_u64(vandq_u64(u, vdupq_n_u64(0xfffffff)));
    uint64x2_t nan = vcgtq_u64(u, vdupq_n_u64(0x7ff0000000000000ULL));
    uint64x2_t need = vorrq_u64(aligned, nan);
    if (__builtin_expect(vmaxvq_u32(vreinterpretq_u32_u64(need)) == 0, 1))
        return vcvt_f32_f64(r);

    float64x2_t hi = vmaxq_f64(a, b), lo = vminq_f64(a, b);
    float64x2_t d = vsubq_f64(vmulq_f64(r, r), hi);
    // A true compare mask represents -1 modulo 2^64.
    u = vsubq_u64(u, vandq_u64(aligned, vcgtq_f64(lo, d)));
    u = vaddq_u64(u, vandq_u64(aligned, vcltq_f64(lo, d)));
    float32x2_t out = vcvt_f32_f64(vreinterpretq_f64_u64(u));
    uint32x2_t inf = vdup_n_u32(0x7f800000u);
    uint32x2_t ax = vreinterpret_u32_f32(vabs_f32(x));
    uint32x2_t ay = vreinterpret_u32_f32(vabs_f32(y));
    uint32x2_t any_inf = vorr_u32(vceq_u32(ax, inf), vceq_u32(ay, inf));
    out = vbsl_f32(vmovn_u64(nan), vreinterpret_f32_u32(vdup_n_u32(0x7fc00000u)), out);
    return vbsl_f32(any_inf, vreinterpret_f32_u32(inf), out);
}
#endif

// Read exactly n elements. out may equal x or y. Other partial overlaps
// between the output and an input are outside the array contract.
static inline void as_if_hypotf_midpoint_array(
    const float *x, const float *y, float *out, size_t n) {
    size_t i = 0;
#if defined(__AVX512F__) && defined(__AVX512VL__) && defined(__AVX512DQ__)
    for (; n-i >= 8; i += 8) {
        __m256 vx = _mm256_loadu_ps(x+i), vy = _mm256_loadu_ps(y+i);
        _mm256_storeu_ps(out+i, as_if_hypotf_midpoint8(vx, vy));
    }
#elif defined(__aarch64__) && defined(__ARM_NEON)
    for (; n-i >= 2; i += 2) {
        float32x2_t vx = vld1_f32(x+i), vy = vld1_f32(y+i);
        vst1_f32(out+i, as_if_hypotf_midpoint2(vx, vy));
    }
#endif
    for (; i < n; ++i) out[i] = as_if_hypotf_midpoint(x[i], y[i]);
}

#endif
