// Correctly rounded binary32 tanh, softplus, cbrt, erf and gelu for AVX2 and
// FMA, 8 lanes.
//
// Each function is one binary64 evaluation in 2 x 4 lanes and one conversion to
// binary32, with no rounding test, branch, gather or second path. The argument
// for correctness and the requirements are those of vmath_avx512.h.
#ifndef AS_IF_VMATH_AVX2_H
#define AS_IF_VMATH_AVX2_H

#include <immintrin.h>
#include <stdint.h>

#if !defined(__AVX2__) || !defined(__FMA__)
#error "vmath_avx2.h needs AVX2 and FMA"
#endif
#if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__
#error "correct rounding needs IEEE arithmetic"
#endif

#include "vmath_avx2.inc"

#define VM_INLINE static inline __attribute__((always_inline))
#define VM_COUNT(t) ((int)(sizeof(t) / sizeof((t)[0])))
#define VM_INV_LN2 0x1.71547652b82fep0
#define VM_CELL(k) (0x1.8p52 / (1 << (k)))
#define VM_INT(x) _mm256_set1_epi32(x)

// Eight binary64 lanes.
typedef struct {
  __m256d a, b;
} vm8_pair;

VM_INLINE vm8_pair vm8_set(double x) {
  return (vm8_pair){_mm256_set1_pd(x), _mm256_set1_pd(x)};
}

#define VM_BINARY(name, op)                                                    \
  VM_INLINE vm8_pair vm8_##name(vm8_pair x, vm8_pair y) {                      \
    return (vm8_pair){op(x.a, y.a), op(x.b, y.b)};                             \
  }
#define VM_TERNARY(name, op)                                                   \
  VM_INLINE vm8_pair vm8_##name(vm8_pair x, vm8_pair y, vm8_pair z) {          \
    return (vm8_pair){op(x.a, y.a, z.a), op(x.b, y.b, z.b)};                   \
  }
VM_BINARY(add, _mm256_add_pd)
VM_BINARY(sub, _mm256_sub_pd)
VM_BINARY(mul, _mm256_mul_pd)
VM_BINARY(div, _mm256_div_pd)
VM_TERNARY(fma, _mm256_fmadd_pd)   // x y + z
VM_TERNARY(fms, _mm256_fmsub_pd)   // x y - z
VM_TERNARY(fnma, _mm256_fnmadd_pd) // z - x y
#undef VM_BINARY
#undef VM_TERNARY

VM_INLINE vm8_pair vm8_widen(__m256 x) {
  return (vm8_pair){_mm256_cvtps_pd(_mm256_castps256_ps128(x)),
                    _mm256_cvtps_pd(_mm256_extractf128_ps(x, 1))};
}

VM_INLINE __m256 vm8_narrow(vm8_pair x) {
  return _mm256_insertf128_ps(_mm256_castps128_ps256(_mm256_cvtpd_ps(x.a)),
                              _mm256_cvtpd_ps(x.b), 1);
}

VM_INLINE __m256 vm8_abs(__m256 x) {
  return _mm256_andnot_ps(_mm256_set1_ps(-0.0f), x);
}

VM_INLINE __m256 vm8_sign(__m256 y, __m256 x) {
  return _mm256_or_ps(y, _mm256_and_ps(_mm256_set1_ps(-0.0f), x));
}

// max(x, 0), and NaN for NaN
VM_INLINE vm8_pair vm8_positive(__m256 x) {
  return vm8_widen(_mm256_max_ps(_mm256_setzero_ps(), x));
}

VM_INLINE vm8_pair vm8_poly(vm8_pair r, const double *c, int n) {
  vm8_pair p = vm8_set(c[n - 1]);
#pragma GCC unroll 16
  for (int i = n - 2; i >= 0; i--)
    p = vm8_fma(p, r, vm8_set(c[i]));
  return p;
}

// AVX2 has no variable permute of binary64 lanes. A table of eight doubles is
// stored as eight low words and eight high words. Two VPERMPS and two unpacks
// then serve eight lanes. The words of a pair are taken in the order
// a0 a1 b0 b1 a2 a3 b2 b3, which the unpacks undo.
VM_INLINE __m256i vm8_low_words(vm8_pair w) {
  return _mm256_castps_si256(
      _mm256_shuffle_ps(_mm256_castpd_ps(w.a), _mm256_castpd_ps(w.b), 0x88));
}

VM_INLINE __m256i vm8_high_words(vm8_pair w) {
  return _mm256_castps_si256(
      _mm256_shuffle_ps(_mm256_castpd_ps(w.a), _mm256_castpd_ps(w.b), 0xdd));
}

VM_INLINE __m256 vm8_select(__m256i i, const void *t) {
  return _mm256_permutevar8x32_ps(_mm256_load_ps((const float *)t), i);
}

// 2^(k/8) from w = VM_CELL(3) + k/8, whose low word is k. The stored high words
// are reduced by j << 17, so adding k << 17 inserts the exponent floor(k/8).
VM_INLINE vm8_pair vm8_scale(vm8_pair w, const uint32_t t[2][8]) {
  __m256i k = vm8_low_words(w);
  __m256 low = vm8_select(k, t[0]);
  __m256 high = _mm256_castsi256_ps(_mm256_add_epi32(
      _mm256_castps_si256(vm8_select(k, t[1])), _mm256_slli_epi32(k, 17)));
  return (vm8_pair){_mm256_castps_pd(_mm256_unpacklo_ps(low, high)),
                    _mm256_castps_pd(_mm256_unpackhi_ps(low, high))};
}

// 2^(x c) = 2^(k/8) p(r), with r = x c - k/8 from one fused subtraction.
VM_INLINE vm8_pair vm8_exp2(vm8_pair x, double c) {
  vm8_pair bias = vm8_set(VM_CELL(3)), w = vm8_fma(x, vm8_set(c), bias);
  vm8_pair r = vm8_fms(x, vm8_set(c), vm8_sub(w, bias));
  return vm8_mul(vm8_scale(w, vm8_exp_scale),
                 vm8_poly(r, vm8_exp_poly, VM_COUNT(vm8_exp_poly)));
}

// One polynomial for each of four cells, k = the nearest integer to y. A row
// holds the low words of four coefficients, then their high words, so one
// VPERMPS with the indices k and k + 4 serves four lanes.
VM_INLINE vm8_pair vm8_piece(vm8_pair y, const uint32_t (*c)[8], int n) {
  vm8_pair bias = vm8_set(VM_CELL(0)), w = vm8_add(y, bias);
  vm8_pair r = vm8_sub(y, vm8_sub(w, bias));
  __m256i four = _mm256_set1_epi64x(4ll << 32);
  __m256i ka = _mm256_or_si256(
      _mm256_castps_si256(_mm256_moveldup_ps(_mm256_castpd_ps(w.a))), four);
  __m256i kb = _mm256_or_si256(
      _mm256_castps_si256(_mm256_moveldup_ps(_mm256_castpd_ps(w.b))), four);
#define VM_ROW(i)                                                              \
  ((vm8_pair){_mm256_castps_pd(vm8_select(ka, c[i])),                          \
              _mm256_castps_pd(vm8_select(kb, c[i]))})
  vm8_pair p = VM_ROW(n - 1);
#pragma GCC unroll 16
  for (int i = n - 2; i >= 0; i--)
    p = vm8_fma(p, r, VM_ROW(i));
#undef VM_ROW
  return p;
}

// As in vmath_avx512.h, with the fused remainder of vm8_exp2.
VM_INLINE __m256 as_if_tanhf_rn8(__m256 x) {
  vm8_pair a = vm8_widen(_mm256_min_ps(_mm256_set1_ps(20), vm8_abs(x)));
  vm8_pair c = vm8_set(2 * VM_INV_LN2), bias = vm8_set(VM_CELL(3));
  vm8_pair w = vm8_fma(a, c, bias), r = vm8_fms(a, c, vm8_sub(w, bias));
  vm8_pair s = vm8_scale(w, vm8_tanh_scale);
  vm8_pair q = vm8_poly(r, vm8_tanh_poly, VM_COUNT(vm8_tanh_poly));
  vm8_pair m = vm8_fma(s, vm8_mul(r, q), vm8_sub(s, vm8_set(1)));
  return vm8_sign(vm8_narrow(vm8_div(m, vm8_add(m, vm8_set(2)))), x);
}

// As in vmath_avx512.h.
VM_INLINE __m256 as_if_softplusf_rn8(__m256 x) {
  __m256 a = _mm256_max_ps(_mm256_or_ps(_mm256_set1_ps(-0.0f), x),
                           _mm256_set1_ps(-105));
  vm8_pair e = vm8_exp2(vm8_widen(a), VM_INV_LN2);
  vm8_pair s = vm8_div(e, vm8_add(e, vm8_set(2)));
  vm8_pair q =
      vm8_poly(vm8_mul(s, s), vm8_softplus_poly, VM_COUNT(vm8_softplus_poly));
  return vm8_narrow(vm8_fma(s, q, vm8_positive(x)));
}

// erf(a) = a Q(y) with y = 1.02 a - 1/2 in four cells on [0, 3.92].
VM_INLINE __m256 as_if_erff_rn8(__m256 x) {
  vm8_pair a =
      vm8_widen(_mm256_min_ps(_mm256_set1_ps(0x1.f5c28ep1f), vm8_abs(x)));
  vm8_pair y = vm8_fma(a, vm8_set(VM_ERF_SLOPE), vm8_set(-0.5));
  return vm8_sign(vm8_narrow(vm8_mul(
                      a, vm8_piece(y, vm8_erf_poly, VM_COUNT(vm8_erf_poly)))),
                  x);
}

// As in vmath_avx512.h, with t = B / (u + 5) - C in four cells.
VM_INLINE __m256 as_if_geluf_rn8(__m256 x) {
  vm8_pair u = vm8_widen(_mm256_min_ps(vm8_abs(x), _mm256_set1_ps(14.7f)));
  vm8_pair e = vm8_exp2(vm8_mul(u, u), -0.5 * VM_INV_LN2);
  vm8_pair t =
      vm8_sub(vm8_div(vm8_set(VM_GELU_B), vm8_add(u, vm8_set(VM_GELU_A))),
              vm8_set(VM_GELU_C));
  vm8_pair R = vm8_piece(t, vm8_gelu_poly, VM_COUNT(vm8_gelu_poly));
  return vm8_sign(vm8_narrow(vm8_fnma(vm8_fms(u, e, vm8_set(VM_GELU_TIE)), R,
                                      vm8_positive(x))),
                  x);
}

// cbrt. In binary64 every nonzero finite |x| = 2^(3q + s) m is normal, s in
// {0, 1, 2} and m in [1, 2). A binary32 cubic in eight cells gives r close to
// |x|^(-1/3). With t = |x| r^2 and d = 1 - t r, the root is t (1 - d)^(-2/3),
// here t (1 + 2/3 d + 5/9 d^2). q = floor(e / 3) for the biased exponent e.
// Zero, infinity and NaN pass through these steps with the right result.
VM_INLINE __m256 as_if_cbrtf_rn8(__m256 x) {
  vm8_pair v = vm8_widen(vm8_abs(x));
  __m256i h = vm8_high_words(v), e = _mm256_srli_epi32(h, 20);
  __m256i q = _mm256_mulhi_epu16(e, VM_INT(21846));
  __m256i s = _mm256_srli_epi32(_mm256_mullo_epi16(e, VM_INT(21846)), 14);
  __m256i cell = _mm256_srli_epi32(h, 17);
  __m256 m = _mm256_castsi256_ps(_mm256_or_si256(
      VM_INT(0x3f800000),
      _mm256_and_si256(_mm256_slli_epi32(h, 3), VM_INT(0x7ffff8))));
  __m256 p = vm8_select(cell, vm8_cbrt_poly[3]);
#pragma GCC unroll 4
  for (int i = 2; i >= 0; i--)
    p = _mm256_fmadd_ps(p, m, vm8_select(cell, vm8_cbrt_poly[i]));
  p = _mm256_mul_ps(p, vm8_select(s, vm8_cbrt_scale));
  p = _mm256_castsi256_ps(_mm256_add_epi32(
      _mm256_castps_si256(p),
      _mm256_sub_epi32(VM_INT(341 << 23), _mm256_slli_epi32(q, 23))));
  // Back from the order of vm8_high_words to lane order.
  p = _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_castps_pd(p), 0xd8));
  vm8_pair r = vm8_widen(p), t = vm8_mul(v, vm8_mul(r, r));
  vm8_pair d = vm8_fnma(t, r, vm8_set(1));
  vm8_pair g =
      vm8_fma(d, vm8_set(0x1.1c71c71c71c72p-1), vm8_set(0x1.5555555555555p-1));
  return vm8_sign(vm8_narrow(vm8_fma(vm8_mul(t, d), g, t)), x);
}

#undef VM_INLINE
#undef VM_COUNT
#undef VM_INV_LN2
#undef VM_CELL
#undef VM_INT
#undef VM_ERF_SLOPE
#undef VM_GELU_A
#undef VM_GELU_B
#undef VM_GELU_C
#undef VM_GELU_TIE
#endif
