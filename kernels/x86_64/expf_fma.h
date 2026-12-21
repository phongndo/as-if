// Cubic coefficients from math/exp2f_data.c, Arm optimized-routines v23.01.
// Copyright (c) 2017-2018, Arm Limited.
// Used here under the MIT option. See LICENSE-MIT for permission and warranty.
// SPDX-License-Identifier: MIT
#ifndef AS_IF_EXPF_FMA_H
#define AS_IF_EXPF_FMA_H

// Target the value bits of glibc's x86-64 __expf_fma on the tested host.
// Requires nearest-even, gradual underflow and masked traps. No guarantees
// about errno, floating-point flags, interposition or other libm versions.
// This is NOT a correctly rounded exponential.
#include "expf_x86.h"

// The bias rounds 32*x/log(2) to an integer and exposes its low bits.
// Keep the FMA residual and the cubic's two independent branches. The
// scale is a binary64 number, including when the final float is subnormal.
#define AS_IF_EXP_EVAL(name, D, set, fma, fms, scale)                          \
  static inline D name(D x) {                                                  \
    D offset = set(0x1.8p52);                                                  \
    D inv = set(0x1.71547652b82fep5);                                          \
    D k = fma(x, inv, offset);                                                 \
    D r = fms(x, inv, k - offset);                                             \
    D a = fma(set(0x1.c6af84b912394p-20), r, set(0x1.ebfce50fac4f3p-13));      \
    D b = fma(set(0x1.62e42ff0c52d6p-6), r, set(1.0));                         \
    return fma(a, r * r, b) * scale(k, 5, as_if_expf_t32);                     \
  }

AS_IF_EXP_EVAL(as_if_expf_poly4, __m256d, _mm256_set1_pd, _mm256_fmadd_pd,
               _mm256_fmsub_pd, as_if_expf_scale4)

static inline __m128 as_if_expf4(__m128 x) {
  return as_if_expf_finish4(x, as_if_expf_poly4(as_if_expf_reduce4(x)));
}

#if defined(__AVX512F__) && defined(__AVX512VL__)
AS_IF_EXP_EVAL(as_if_expf_poly8, __m512d, _mm512_set1_pd, _mm512_fmadd_pd,
               _mm512_fmsub_pd, as_if_expf_scale8)

static inline __m256 as_if_expf8(__m256 x) {
  return as_if_expf_finish8(x, as_if_expf_poly8(as_if_expf_reduce8(x)));
}
#endif
#undef AS_IF_EXP_EVAL
#endif
