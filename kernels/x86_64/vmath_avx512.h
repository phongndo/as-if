// Correctly rounded binary32 tanh, softplus, cbrt, erf and gelu for AVX-512, 16
// lanes.
//
// Each function is one binary64 evaluation in 2 x 8 lanes and one conversion to
// binary32. There is no rounding test, branch, gather or second path. None is
// needed because the coefficients were fitted to the inputs whose exact result
// lies closest to a rounding boundary, and every one of the 2^32 inputs was
// then compared with the scalar core. That comparison, not an error bound, is
// the evidence. See docs/vmath.md.
//
// Needs rounding to nearest, gradual underflow and masked traps. Flags are not
// specified. NaN results have the bits of the scalar core.
#ifndef AS_IF_VMATH_AVX512_H
#define AS_IF_VMATH_AVX512_H

#include <immintrin.h>

#if !defined(__AVX512F__) || !defined(__AVX512DQ__)
#error "vmath_avx512.h needs AVX-512 F and DQ"
#endif
#if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__
#error "correct rounding needs IEEE arithmetic"
#endif

#include "vmath_avx512.inc"

#define VM_INLINE static inline __attribute__((always_inline))
#define VM_SET(x) _mm512_set1_pd(x)
#define VM_COUNT(t) ((int)(sizeof(t) / sizeof((t)[0])))
#define VM_INV_LN2 0x1.71547652b82fep0
// Added to |y| < 2^40, 1.5 * 2^(52-k) leaves y rounded to a multiple of 2^-k
// and the low bits of that multiple in the low bits of the sum.
#define VM_CELL(k) (0x1.8p52 / (1 << (k)))
#define VM_DOWN(a, b)                                                          \
  _mm512_add_round_pd(a, b, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC)
#define VM_UP(a, b)                                                            \
  _mm512_add_round_pd(a, b, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC)
// Exact remainder of y at a multiple of 2^-k: nearest, below or above.
#define VM_REST_NEAR(y, k) _mm512_reduce_pd(y, (k) << 4 | 8)
#define VM_REST_DOWN(y, k) _mm512_reduce_pd(y, (k) << 4 | 9)
#define VM_REST_UP(y, k) _mm512_reduce_pd(y, (k) << 4 | 10)

VM_INLINE __m512d vm16_select8(__m512d cell, const double *t) {
  return _mm512_permutexvar_pd(_mm512_castpd_si512(cell), _mm512_load_pd(t));
}

VM_INLINE __m512d vm16_select16(__m512d cell, const double *t) {
  return _mm512_permutex2var_pd(_mm512_load_pd(t), _mm512_castpd_si512(cell),
                                _mm512_load_pd(t + 8));
}

VM_INLINE __m512d vm16_poly(__m512d r, const double *c, int n) {
  __m512d p = VM_SET(c[n - 1]);
#pragma GCC unroll 16
  for (int i = n - 2; i >= 0; i--)
    p = _mm512_fmadd_pd(p, r, VM_SET(c[i]));
  return p;
}

// One polynomial per cell. c[i][cell] is the coefficient of r^i.
VM_INLINE __m512d vm16_piece(__m512d cell, __m512d r, const double (*c)[16],
                             int n) {
  __m512d p = vm16_select16(cell, c[n - 1]);
#pragma GCC unroll 16
  for (int i = n - 2; i >= 0; i--)
    p = _mm512_fmadd_pd(p, r, vm16_select16(cell, c[i]));
  return p;
}

// 2^y = 2^floor(y) * 2^(j/8) * p(r), with r = y mod 1/8. VSCALEFPD takes the
// floor itself and handles any y.
VM_INLINE __m512d vm16_exp2(__m512d y) {
  __m512d r = VM_REST_DOWN(y, 3), cell = VM_DOWN(y, VM_SET(VM_CELL(3)));
  __m512d p = vm16_poly(r, vm16_exp_poly, VM_COUNT(vm16_exp_poly));
  return _mm512_scalef_pd(_mm512_mul_pd(vm16_select8(cell, vm16_exp_scale), p),
                          y);
}

VM_INLINE __m512d vm16_low(__m512 x) {
  return _mm512_cvtps_pd(_mm512_castps512_ps256(x));
}

VM_INLINE __m512d vm16_high(__m512 x) {
  return _mm512_cvtps_pd(_mm512_extractf32x8_ps(x, 1));
}

VM_INLINE __m512 vm16_join(__m512d low, __m512d high) {
  return _mm512_insertf32x8(_mm512_castps256_ps512(_mm512_cvtpd_ps(low)),
                            _mm512_cvtpd_ps(high), 1);
}

// y | (x & 0x80000000)
VM_INLINE __m512 vm16_sign(__m512 y, __m512 x) {
  return _mm512_castsi512_ps(
      _mm512_ternarylogic_epi32(_mm512_castps_si512(y), _mm512_castps_si512(x),
                                _mm512_set1_epi32((int)0x80000000), 0xf8));
}

// tanh(x) = m / (m + 2) with m = e^(2x) - 1 = (s - 1) + s r q(r).
// s = 2^(k/8) for the nearest k/8 to y = 2x / ln 2, and r = y - k/8.
VM_INLINE __m512d vm16_tanh(__m512d x) {
  __m512d y = _mm512_mul_pd(x, VM_SET(2 * VM_INV_LN2));
  __m512d r = VM_REST_NEAR(y, 3);
  __m512d cell = _mm512_add_pd(y, VM_SET(VM_CELL(3)));
  __m512d s = _mm512_scalef_pd(vm16_select8(cell, vm16_tanh_scale),
                               _mm512_sub_pd(y, r));
  __m512d q = vm16_poly(r, vm16_tanh_poly, VM_COUNT(vm16_tanh_poly));
  __m512d m =
      _mm512_fmadd_pd(s, _mm512_mul_pd(r, q), _mm512_sub_pd(s, VM_SET(1)));
  return _mm512_div_pd(m, _mm512_add_pd(m, VM_SET(2)));
}

// The quotient is not odd in rounding and loses the sign of -0, hence |x|.
// tanh rounds to 1 from 9.02 on.
VM_INLINE __m512 as_if_tanhf_rn16(__m512 x) {
  __m512 a = _mm512_min_ps(_mm512_set1_ps(20), _mm512_abs_ps(x));
  return vm16_sign(vm16_join(vm16_tanh(vm16_low(a)), vm16_tanh(vm16_high(a))),
                   x);
}

// softplus(x) = max(x, 0) + ln(1 + e) with e = e^-|x|, and
// ln(1 + e) = 2 atanh(s) = s q(s^2) with s = e / (2 + e) <= 1/3.
VM_INLINE __m512d vm16_softplus(__m512d x, __m512d a) {
  __m512d e = vm16_exp2(_mm512_mul_pd(a, VM_SET(VM_INV_LN2)));
  __m512d s = _mm512_div_pd(e, _mm512_add_pd(e, VM_SET(2)));
  __m512d q = vm16_poly(_mm512_mul_pd(s, s), vm16_softplus_poly,
                        VM_COUNT(vm16_softplus_poly));
  return _mm512_fmadd_pd(s, q, _mm512_max_pd(VM_SET(0), x));
}

// a = -|x|. The maximum turns NaN into -200, and max(x, 0) brings it back.
VM_INLINE __m512 as_if_softplusf_rn16(__m512 x) {
  __m512 a = _mm512_max_ps(_mm512_or_ps(x, _mm512_set1_ps(-0.0f)),
                           _mm512_set1_ps(-200));
  return vm16_join(vm16_softplus(vm16_low(x), vm16_low(a)),
                   vm16_softplus(vm16_high(x), vm16_high(a)));
}

// erf(a) = p_k(y - k), with k the nearest integer to y = a (5.75 - 0.46 a).
// This map gives 16 cells on [0, 3.92], narrow ones near 0 where erf bends
// most. Cell 0 has no constant term, so small results keep their relative
// accuracy.
VM_INLINE __m512d vm16_erf(__m512d a) {
  __m512d y = _mm512_mul_pd(
      a, _mm512_fnmadd_pd(a, VM_SET(VM_ERF_BEND), VM_SET(VM_ERF_SLOPE)));
  return vm16_piece(_mm512_add_pd(y, VM_SET(VM_CELL(0))), VM_REST_NEAR(y, 0),
                    vm16_erf_poly, VM_COUNT(vm16_erf_poly));
}

// erf rounds to 1 from 3.92 on.
VM_INLINE __m512 as_if_erff_rn16(__m512 x) {
  __m512 a = _mm512_min_ps(_mm512_set1_ps(0x1.f5c28ep1f), _mm512_abs_ps(x));
  return vm16_sign(vm16_join(vm16_erf(vm16_low(a)), vm16_erf(vm16_high(a))), x);
}

// gelu(x) = max(x, 0) - u e^(-u^2/2) R(t), where u = |x|, t = B / (u + A) and
// R = e^(u^2/2) erfc(u / sqrt 2) / 2 is smooth in t, with 16 cells of width
// 1/16. For odd subnormal x the result is a hair above the tie x/2. VM_GELU_TIE
// is far below every other rounding boundary and pushes these results off the
// tie.
VM_INLINE __m512d vm16_gelu(__m512d x, __m512d u) {
  __m512d e =
      vm16_exp2(_mm512_mul_pd(_mm512_mul_pd(u, u), VM_SET(-0.5 * VM_INV_LN2)));
  __m512d t =
      _mm512_div_pd(VM_SET(VM_GELU_B), _mm512_add_pd(u, VM_SET(VM_GELU_A)));
  __m512d R = vm16_piece(VM_UP(t, VM_SET(VM_CELL(4))), VM_REST_UP(t, 4),
                         vm16_gelu_poly, VM_COUNT(vm16_gelu_poly));
  return _mm512_fnmadd_pd(_mm512_fmsub_pd(u, e, VM_SET(VM_GELU_TIE)), R,
                          _mm512_max_pd(VM_SET(0), x));
}

// The minimum turns NaN into 16, and max(x, 0) brings it back.
VM_INLINE __m512 as_if_geluf_rn16(__m512 x) {
  __m512 u = _mm512_min_ps(_mm512_abs_ps(x), _mm512_set1_ps(16));
  return vm16_sign(vm16_join(vm16_gelu(vm16_low(x), vm16_low(u)),
                             vm16_gelu(vm16_high(x), vm16_high(u))),
                   x);
}

// cbrt. |x| = 2^(3q) z with z = 2^s m, s in {0, 1, 2} and m in [1, 2), also for
// subnormal x. For the exponent e, k = e / 3 + 1/16 has the floor q, and
// rounded to quarters its fraction is 0, 2 or 3 for s = 0, 1 or 2. A binary32
// parabola in 16 cells gives r close to z^(-1/3). With t = z r^2 and d = 1 - t
// r, the root is t (1 - d)^(-2/3), here t (1 + 2/3 d + 5/9 d^2). VSCALEFPS
// multiplies by 2^q. Zero, infinity and NaN pass through these steps with the
// right result.
VM_INLINE __m512d vm16_cbrt(__m512d z, __m512d r) {
  __m512d t = _mm512_mul_pd(z, _mm512_mul_pd(r, r));
  __m512d d = _mm512_fnmadd_pd(t, r, VM_SET(1));
  __m512d g = _mm512_fmadd_pd(d, VM_SET(0x1.1c71c71c71c72p-1),
                              VM_SET(0x1.5555555555555p-1));
  return _mm512_fmadd_pd(_mm512_mul_pd(t, d), g, t);
}

VM_INLINE __m512 vm16_select_ps(__m512i cell, const float *t) {
  return _mm512_permutexvar_ps(cell, _mm512_load_ps(t));
}

VM_INLINE __m512 as_if_cbrtf_rn16(__m512 x) {
  __m512 k =
      _mm512_fmadd_ps(_mm512_getexp_ps(x), _mm512_set1_ps(0x1.555556p-2f),
                      _mm512_set1_ps(0x1p-4f));
  __m512 m = _mm512_getmant_ps(x, _MM_MANT_NORM_1_2, _MM_MANT_SIGN_zero);
  __m512i s = _mm512_castps_si512(_mm512_add_ps(k, _mm512_set1_ps(0x1.8p21f)));
  __m512i cell = _mm512_srli_epi32(_mm512_castps_si512(m), 19);
  __m512 r = _mm512_fmadd_ps(vm16_select_ps(cell, vm16_cbrt_poly[2]), m,
                             vm16_select_ps(cell, vm16_cbrt_poly[1]));
  r = _mm512_fmadd_ps(r, m, vm16_select_ps(cell, vm16_cbrt_poly[0]));
  r = _mm512_mul_ps(r, vm16_select_ps(s, vm16_cbrt_scale));
  __m512 z = _mm512_mul_ps(m, vm16_select_ps(s, vm16_cbrt_power));
  __m512 y = vm16_join(vm16_cbrt(vm16_low(z), vm16_low(r)),
                       vm16_cbrt(vm16_high(z), vm16_high(r)));
  return vm16_sign(_mm512_scalef_ps(y, k), x);
}

#undef VM_INLINE
#undef VM_SET
#undef VM_COUNT
#undef VM_INV_LN2
#undef VM_CELL
#undef VM_DOWN
#undef VM_UP
#undef VM_REST_NEAR
#undef VM_REST_DOWN
#undef VM_REST_UP
#undef VM_ERF_SLOPE
#undef VM_ERF_BEND
#undef VM_GELU_A
#undef VM_GELU_B
#undef VM_GELU_TIE
#endif
