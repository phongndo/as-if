#ifndef AS_IF_EXPF_ROUND_H
#define AS_IF_EXPF_ROUND_H
#include "expf_x86.h"

// Each entry point maps 4 or 8 binary32 values to RN32(exp(x)). The final
// suffix is the number of binary64 scales, including the implicit unit in
// the table-free case. No midpoint patching or lane fallback. See
// tests/kernels/expf/design.py for the exact coefficient and scale derivation.
#define AS_IF_EXP_RN(width, D, set, fma, fms)                                  \
  static inline __attribute__((always_inline)) D as_if_expf_rn_poly##width(    \
      D x, int k, const double *scale, const double *c, int d) {               \
    D offset = set(0x1.8p52);                                                  \
    D inv = set(0x1.71547652b82fep0 * (1 << k));                               \
    D w = fma(x, inv, offset);                                                 \
    D r = fms(x, inv, w - offset);                                             \
    D u = r * r;                                                               \
    int i = (d - 1) & ~1;                                                      \
    D t = d & 1 ? set(c[i]) : fma(set(c[i + 1]), r, set(c[i]));                \
    for (i -= 2; i >= 0; i -= 2)                                               \
      t = fma(t, u, fma(set(c[i + 1]), r, set(c[i])));                         \
    return fma(t, r, set(1.0)) * as_if_expf_scale##width(w, k, scale);         \
  }

#define AS_IF_EXP_METHOD(width, V, n, k, t)                                    \
  static inline V as_if_expf_rn##width##_##n(V x) {                            \
    const int d = sizeof(as_if_expf_c##n) / sizeof(double);                    \
    return as_if_expf_finish##width(                                           \
        x, as_if_expf_rn_poly##width(as_if_expf_reduce##width(x), k, t,        \
                                     as_if_expf_c##n, d));                     \
  }

#define AS_IF_EXP_FAMILY(width, V)                                             \
  AS_IF_EXP_METHOD(width, V, 1, 0, (const double *)0)                          \
  AS_IF_EXP_METHOD(width, V, 2, 1, as_if_expf_t2)                              \
  AS_IF_EXP_METHOD(width, V, 4, 2, as_if_expf_t4)                              \
  AS_IF_EXP_METHOD(width, V, 8, 3, as_if_expf_t8)                              \
  AS_IF_EXP_METHOD(width, V, 16, 4, as_if_expf_t16)                            \
  AS_IF_EXP_METHOD(width, V, 32, 5, as_if_expf_t32)

AS_IF_EXP_RN(4, __m256d, _mm256_set1_pd, _mm256_fmadd_pd, _mm256_fmsub_pd)
AS_IF_EXP_FAMILY(4, __m128)
#if defined(__AVX512F__) && defined(__AVX512VL__)
AS_IF_EXP_RN(8, __m512d, _mm512_set1_pd, _mm512_fmadd_pd, _mm512_fmsub_pd)
AS_IF_EXP_FAMILY(8, __m256)
#endif
#undef AS_IF_EXP_FAMILY
#undef AS_IF_EXP_METHOD
#undef AS_IF_EXP_RN
#endif
