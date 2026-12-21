/* One rounding, RN32(1/sqrt(x)). This is a different operation from
 * 1.0f/sqrtf(x). RN-even, gradual underflow, nontrapping, value bits
 * only, NaNs by quiet class. Source and destination must be disjoint.
 * The reduced graphs assume binary32 positive seeds within the stated
 * relative errors. The intrinsics retain each indicated rounding.
 * See docs/direct-root.md for the filters and their limitations. */
#ifndef AS_IF_DIRECT_ROOT_H
#define AS_IF_DIRECT_ROOT_H

#include <immintrin.h>
#include <stddef.h>
#include <stdint.h>

#if !defined(__AVX2__) || !defined(__FMA__)
#error "direct_root requires AVX2 and FMA"
#endif

// The leading five operations keep the estimate on the correct pair
// of neighbors close to rounding boundaries. |g*sqrt(x)-1| <= 1.5*2^-12.
// The additive correction lies strictly between 2^-48 and 1.5*2^-48.
static inline __m256 asif_refine12(__m256 x, __m256 g) {
    const __m256 one = _mm256_set1_ps(1.0f), half = _mm256_set1_ps(0.5f);
    __m256 s0 = _mm256_mul_ps(x, g);
    __m256 r0 = _mm256_fnmadd_ps(s0, g, one);
    __m256 p = _mm256_fmadd_ps(_mm256_set1_ps(0.375f), r0, half);
    return _mm256_fmadd_ps(_mm256_mul_ps(g, r0), p, g);
}

// UnscaledCubic.positive proves this also works on the original exponent.
// The VRSQRTPS estimate itself still needs a normal input.
static inline __m256 asif_direct_seed12(__m256 x, __m256 g) {
    const __m256 one = _mm256_set1_ps(1.0f), half = _mm256_set1_ps(0.5f);
    __m256 y = asif_refine12(x, g);
    __m256 s = _mm256_mul_ps(x, y);
    __m256 e = _mm256_fmsub_ps(x, y, s);
    __m256 t = _mm256_fnmadd_ps(s, y, one);
    __m256 r = _mm256_fnmadd_ps(e, y, t);
    __m256 u = _mm256_fmadd_ps(half, r, _mm256_set1_ps(0x1.4p-48f));
    return _mm256_fmadd_ps(y, u, y);
}

static inline __m256 asif_unscaled_normal8(__m256 x) {
    return asif_direct_seed12(x, _mm256_rsqrt_ps(x));
}

static inline __m256 asif_direct_normal8(__m256 x) {
    __m256i u = _mm256_castps_si256(x);
    __m256i b = _mm256_and_si256(_mm256_sub_epi32(u, _mm256_set1_epi32(0x3f800000)),
                                 _mm256_set1_epi32(-0x1000000));
    __m256 a = _mm256_castsi256_ps(_mm256_sub_epi32(u, b));
    __m256 z = asif_direct_seed12(a, _mm256_rsqrt_ps(a));
    return _mm256_castsi256_ps(_mm256_sub_epi32(_mm256_castps_si256(z), _mm256_srai_epi32(b, 1)));
}

enum asif_root8_path {
    ASIF_ROOT8_REDUCED, ASIF_ROOT8_UNSCALED, ASIF_ROOT8_CONVERT, ASIF_ROOT8_SUBTRACT
};

// Preserve ordinary lanes in mixed vectors. Select exceptional values by
// integer tests, including negative subnormals which some estimates treat
// as negative zero. Each caller fixes path at compile time.
static inline __m256 asif_direct8_impl(__m256 x, enum asif_root8_path path) {
    int unscaled = path != ASIF_ROOT8_REDUCED;
    __m256i u = _mm256_castps_si256(x);
    const __m256i inf = _mm256_set1_epi32(0x7f800000), zero = _mm256_setzero_si256();
    __m256i finite = _mm256_cmpgt_epi32(inf, u);
    __m256i normal = _mm256_cmpgt_epi32(u, _mm256_set1_epi32(0x007fffff));
    if (_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_and_si256(finite, normal))) == 255)
        return unscaled ? asif_unscaled_normal8(x) : asif_direct_normal8(x);
    __m256i keep = _mm256_and_si256(finite, _mm256_cmpgt_epi32(u, zero));
    __m256i tiny = _mm256_andnot_si256(normal, keep);
    __m256 a = _mm256_blendv_ps(_mm256_set1_ps(1.0f), x, _mm256_castsi256_ps(keep));
    // Positive subnormal u*2^-149. Only these lanes use lifted.
    // See AsIf/Optimizations/FastLift.lean for the two exact identities.
    __m256 lifted;
    if (path == ASIF_ROOT8_CONVERT) {
        lifted = _mm256_cvtepi32_ps(_mm256_add_epi32(u, u)); // 2u < 2^24
    } else if (path == ASIF_ROOT8_SUBTRACT) {
        __m256 bias = _mm256_set1_ps(0x1p-102f);
        lifted = _mm256_sub_ps(_mm256_or_ps(a, bias), bias); // u*2^-125
    } else {
        lifted = _mm256_mul_ps(a, _mm256_set1_ps(0x1p24f));
    }
    __m256 scaled = _mm256_blendv_ps(a, lifted, _mm256_castsi256_ps(tiny));
    __m256i z =
        _mm256_castps_si256(unscaled ? asif_unscaled_normal8(scaled) : asif_direct_normal8(scaled));
    int adjust = path == ASIF_ROOT8_CONVERT ? 75 : 12;
    z = _mm256_add_epi32(z, _mm256_and_si256(tiny, _mm256_set1_epi32(adjust << 23)));
    __m256i other = _mm256_andnot_si256(_mm256_cmpeq_epi32(u, inf), _mm256_set1_epi32(0x7fc00000));
    __m256i iszero = _mm256_cmpeq_epi32(_mm256_add_epi32(u, u), zero);
    other = _mm256_blendv_epi8(other, _mm256_or_si256(u, inf), iszero);
    return _mm256_castsi256_ps(_mm256_blendv_epi8(other, z, keep));
}

static inline __m256 asif_direct8(__m256 x) {
    return asif_direct8_impl(x, ASIF_ROOT8_REDUCED);
}
static inline __m256 asif_unscaled8(__m256 x) {
    return asif_direct8_impl(x, ASIF_ROOT8_UNSCALED);
}
static inline __m256 asif_converted8(__m256 x) {
    return asif_direct8_impl(x, ASIF_ROOT8_CONVERT);
}
static inline __m256 asif_subtracted8(__m256 x) {
    return asif_direct8_impl(x, ASIF_ROOT8_SUBTRACT);
}

static inline void asif_direct_array8(float *restrict out, const float *restrict in, size_t n,
                                      enum asif_root8_path path) {
    for (; n >= 8; n -= 8, in += 8, out += 8)
        _mm256_storeu_ps(out, asif_direct8_impl(_mm256_loadu_ps(in), path));
    if (n) {
        __m256i m = _mm256_cmpgt_epi32(_mm256_set1_epi32((int)n),
                                       _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7));
        _mm256_maskstore_ps(out, m, asif_direct8_impl(_mm256_maskload_ps(in, m), path));
    }
}

static inline void asif_direct_avx2(float *restrict out, const float *restrict in, size_t n) {
    asif_direct_array8(out, in, n, ASIF_ROOT8_REDUCED);
}
static inline void asif_unscaled_avx2(float *restrict out, const float *restrict in, size_t n) {
    asif_direct_array8(out, in, n, ASIF_ROOT8_UNSCALED);
}
static inline void asif_converted_avx2(float *restrict out, const float *restrict in, size_t n) {
    asif_direct_array8(out, in, n, ASIF_ROOT8_CONVERT);
}
static inline void asif_subtracted_avx2(float *restrict out, const float *restrict in, size_t n) {
    asif_direct_array8(out, in, n, ASIF_ROOT8_SUBTRACT);
}

#ifdef __AVX512F__
// Plain14.update_bound gives a 1.594 U estimate, inside the uniform
// guarantee of LinearIEEE.positive. Halving the seed is exact even
// when halving the input would lose a bit.
static inline __m512 asif_refine14(__m512 x, __m512 g) {
    __m512 half = _mm512_set1_ps(0.5f);
    __m512 s = _mm512_mul_ps(x, g);
    __m512 h = _mm512_mul_ps(half, g);
    __m512 d = _mm512_fnmadd_ps(h, s, half);
    return _mm512_fmadd_ps(g, d, g);
}

// Positive finite, including subnormals when DAZ is off.
static inline __m512 asif_unscaled_positive16(__m512 x) {
    __m512 y = asif_refine14(x, _mm512_rsqrt14_ps(x));
    __m512 s = _mm512_mul_ps(x, y);
    __m512 e = _mm512_fmsub_ps(x, y, s);
    __m512 t = _mm512_fnmadd_ps(s, y, _mm512_set1_ps(1));
    __m512 r = _mm512_fnmadd_ps(e, y, t);
    __m512 u = _mm512_fmadd_ps(_mm512_set1_ps(0.5f), r, _mm512_set1_ps(0x1.4p-48f));
    return _mm512_fmadd_ps(y, u, y);
}

// For x in [1,4), |g*sqrt(x)-1| <= 2^-14. The two offsets in the
// first step prevent a misrounding in the last FMA. Both are required.
static inline __m512 asif_direct_seed14(__m512 x, __m512 g) {
    __m512 half = _mm512_set1_ps(0.5f);
    __m512 h = _mm512_mul_ps(half, x);
    __m512 a = _mm512_fmsub_ps(g, g, _mm512_set1_ps(0x1.2p-24f));
    __m512 d = _mm512_fnmadd_ps(h, a, _mm512_set1_ps(0x1.fffffap-2f));
    __m512 y = _mm512_fmadd_ps(g, d, g);
    __m512 s = _mm512_mul_ps(y, y);
    __m512 e = _mm512_fmsub_ps(y, y, s);
    __m512 t = _mm512_fnmadd_ps(h, s, half);
    __m512 r = _mm512_fnmadd_ps(h, e, t);
    return _mm512_fmadd_ps(y, r, y);
}

// Alternative for weaker seeds. |g*sqrt(x)-1| <= 5042*2^-24.
// Only the quadratic FMA rounds toward positive infinity.
static inline __m512 asif_direct_up(__m512 x, __m512 g) {
    __m512 half = _mm512_set1_ps(0.5f);
    __m512 h = _mm512_mul_ps(half, x);
    __m512 d = _mm512_fnmadd_ps(h, _mm512_mul_ps(g, g), half);
    __m512 y = _mm512_fmadd_ps(g, d, g);
    __m512 s = _mm512_mul_ps(y, y);
    __m512 e = _mm512_fmsub_ps(y, y, s);
    __m512 t = _mm512_fnmadd_ps(h, s, half);
    __m512 r = _mm512_fnmadd_ps(h, e, t);
    __m512 u = _mm512_fmadd_round_ps(r, r, r, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
    return _mm512_fmadd_ps(y, u, y);
}

static inline __m512 asif_direct_normal16(__m512 x) {
    __m512i u = _mm512_castps_si512(x);
    __m512i b = _mm512_and_si512(_mm512_sub_epi32(u, _mm512_set1_epi32(0x3f800000)),
                                 _mm512_set1_epi32(-0x1000000));
    __m512 a = _mm512_castsi512_ps(_mm512_sub_epi32(u, b));
    __m512 z = asif_direct_seed14(a, _mm512_rsqrt14_ps(a));
    return _mm512_castsi512_ps(_mm512_sub_epi32(_mm512_castps_si512(z), _mm512_srai_epi32(b, 1)));
}

static inline __m512 asif_direct16_impl(__m512 x, int unscaled) {
    __m512i u = _mm512_castps_si512(x);
    int first = unscaled ? 1 : 0x00800000;
    const __m512i low = _mm512_set1_epi32(first), inf = _mm512_set1_epi32(0x7f800000);
    __mmask16 bad = _mm512_cmp_epu32_mask(_mm512_sub_epi32(u, low),
                                          _mm512_set1_epi32(0x7f800000 - first), _MM_CMPINT_GE);
    if (!bad)
        return unscaled ? asif_unscaled_positive16(x) : asif_direct_normal16(x);
    __mmask16 keep =
        _mm512_cmpgt_epi32_mask(u, _mm512_setzero_si512()) & _mm512_cmplt_epi32_mask(u, inf);
    __mmask16 tiny = unscaled ? 0 : bad & keep;
    __m512 a = _mm512_mask_mov_ps(_mm512_set1_ps(1.0f), keep, x);
    a = _mm512_mask_mul_ps(a, tiny, a, _mm512_set1_ps(0x1p24f));
    __m512i z =
        _mm512_castps_si512(unscaled ? asif_unscaled_positive16(a) : asif_direct_normal16(a));
    z = _mm512_mask_add_epi32(z, tiny, z, _mm512_set1_epi32(12 << 23));
    __m512i other = _mm512_maskz_set1_epi32(_mm512_cmpneq_epi32_mask(u, inf), 0x7fc00000);
    __mmask16 iszero = _mm512_cmpeq_epi32_mask(_mm512_add_epi32(u, u), _mm512_setzero_si512());
    other = _mm512_mask_or_epi32(other, iszero, u, inf);
    return _mm512_castsi512_ps(_mm512_mask_mov_epi32(other, keep, z));
}

static inline __m512 asif_direct16(__m512 x) {
    return asif_direct16_impl(x, 0);
}
static inline __m512 asif_unscaled16(__m512 x) {
    return asif_direct16_impl(x, 1);
}

static inline void asif_direct_array16(float *restrict out, const float *restrict in, size_t n,
                                       int unscaled) {
    for (; n >= 16; n -= 16, in += 16, out += 16)
        _mm512_storeu_ps(out, asif_direct16_impl(_mm512_loadu_ps(in), unscaled));
    if (n) {
        __mmask16 mask = (__mmask16)((1u << n) - 1);
        _mm512_mask_storeu_ps(out, mask,
                              asif_direct16_impl(_mm512_maskz_loadu_ps(mask, in), unscaled));
    }
}

static inline void asif_direct_avx512(float *restrict out, const float *restrict in, size_t n) {
    asif_direct_array16(out, in, n, 0);
}
static inline void asif_unscaled_avx512(float *restrict out, const float *restrict in, size_t n) {
    asif_direct_array16(out, in, n, 1);
}
#endif
#endif
