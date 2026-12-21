#ifndef AS_IF_EXPF_X86_H
#define AS_IF_EXPF_X86_H

// Value bits only, RN-even, gradual underflow, masked traps. Explicit FMA
// and separate binary64 operations. Build without reassociation or fast math.
#include <float.h>
#include <immintrin.h>

#if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__ || FLT_EVAL_METHOD != 0
#error "SIMD exponential requires IEEE arithmetic"
#endif
#if !defined(__AVX2__) || !defined(__FMA__)
#error "SIMD exponential requires AVX2 and FMA"
#endif

#include "expf_round.inc"

// The reduction computes w = 1.5 * 2^52 + m, where m is a small signed
// integer. For N = 2^k, shifting its encoding left by 52-k supplies both
// floor(m/N) exponent steps and j << (52-k) for j = m mod N. The latter
// has already been subtracted in the stored table words. The bias vanishes.
static inline __attribute__((always_inline)) __m256d
as_if_expf_scale4(__m256d w, int k, const double *p) {
  __m256i b = _mm256_castpd_si256(w);
  __m256d t;
  if (k == 0) {
    t = _mm256_set1_pd(1.0);
  } else if (k == 1) {
    t = _mm256_blendv_pd(_mm256_set1_pd(1.0), _mm256_set1_pd(p[1]),
                         _mm256_castsi256_pd(_mm256_slli_epi64(b, 63)));
  } else {
    __m256i j = _mm256_and_si256(b, _mm256_set1_epi64x((1 << k) - 1));
    t = _mm256_i64gather_pd(p, j, 8);
  }
  return _mm256_castsi256_pd(
      _mm256_add_epi64(_mm256_castpd_si256(t), _mm256_slli_epi64(b, 52 - k)));
}

// Clamp before reduction. Both endpoints narrow to the same values as
// more extreme inputs. Restore NaNs only in their own lanes, quieted.
static inline __m256d as_if_expf_reduce4(__m128 x) {
  return _mm256_cvtps_pd(
      _mm_max_ps(_mm_min_ps(x, _mm_set1_ps(90)), _mm_set1_ps(-105)));
}

static inline __m128 as_if_expf_finish4(__m128 x, __m256d y) {
  return _mm_blendv_ps(_mm256_cvtpd_ps(y), _mm_add_ps(x, x),
                       _mm_cmpunord_ps(x, x));
}

#if defined(__AVX512F__) && defined(__AVX512VL__)
static inline
    __attribute__((always_inline)) __m512d as_if_expf_scale8(__m512d w, int k,
                                                             const double *p) {
  __m512i b = _mm512_castpd_si512(w), t;
  if (k == 0) {
    t = _mm512_castpd_si512(_mm512_set1_pd(1.0));
  } else if (k <= 3) {
    __m512d v;
    if (k == 1)
      v = _mm512_castps_pd(
          _mm512_broadcast_f32x4(_mm_castpd_ps(_mm_load_pd(p))));
    else if (k == 2)
      v = _mm512_broadcast_f64x4(_mm256_load_pd(p));
    else
      v = _mm512_load_pd(p);
    t = _mm512_permutexvar_epi64(b, _mm512_castpd_si512(v));
  } else {
    t = _mm512_permutex2var_epi64(_mm512_load_si512(p), b,
                                  _mm512_load_si512(p + 8));
    if (k == 5) {
      __m512i hi = _mm512_permutex2var_epi64(_mm512_load_si512(p + 16), b,
                                             _mm512_load_si512(p + 24));
      t = _mm512_mask_blend_epi64(
          _mm512_test_epi64_mask(b, _mm512_set1_epi64(16)), t, hi);
    }
  }
  return _mm512_castsi512_pd(_mm512_add_epi64(t, _mm512_slli_epi64(b, 52 - k)));
}

static inline __m512d as_if_expf_reduce8(__m256 x) {
  return _mm512_cvtps_pd(_mm256_max_ps(_mm256_min_ps(x, _mm256_set1_ps(90)),
                                       _mm256_set1_ps(-105)));
}

static inline __m256 as_if_expf_finish8(__m256 x, __m512d y) {
  return _mm256_mask_add_ps(_mm512_cvtpd_ps(y),
                            _mm256_cmp_ps_mask(x, x, _CMP_UNORD_Q), x, x);
}
#endif
#endif
