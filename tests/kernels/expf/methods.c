#include "methods.h"
#include "expf_fma.h"
#include "expf_round.h"
#include <math.h>

#define ARGS const float *restrict x, float *restrict y, size_t n
#define VEC(name, w, load, store, op)                                          \
  void run_##name(ARGS) {                                                      \
    for (size_t i = 0; i < n; i += w)                                          \
      store(y + i, op(load(x + i)));                                           \
  }

#define RN(w, load, store, count)                                              \
  VEC(rn##w##x##count, w, load, store, as_if_expf_rn##w##_##count)
#define FAMILY(w, load, store)                                                 \
  VEC(fma##w, w, load, store, as_if_expf##w)                                   \
  RN(w, load, store, 1)                                                        \
  RN(w, load, store, 2)                                                        \
  RN(w, load, store, 4)                                                        \
  RN(w, load, store, 8)                                                        \
  RN(w, load, store, 16)                                                       \
  RN(w, load, store, 32)

#if WIDTH == 4
FAMILY(4, _mm_loadu_ps, _mm_storeu_ps)

#elif WIDTH == 8
FAMILY(8, _mm256_loadu_ps, _mm256_storeu_ps)

#elif WIDTH == 16
#include "math_core_avx512.h"

extern __m256 _ZGVdN8v_expf(__m256);
extern __m512 _ZGVeN16v_expf(__m512);

VEC(mvec8, 8, _mm256_loadu_ps, _mm256_storeu_ps, _ZGVdN8v_expf)
VEC(mvec16, 16, _mm512_loadu_ps, _mm512_storeu_ps, _ZGVeN16v_expf)
VEC(old16, 16, _mm512_loadu_ps, _mm512_storeu_ps, as_if_expf_avx512)

void run_old1(ARGS) {
  for (size_t i = 0; i < n; ++i)
    y[i] = as_if_expf_cr(x[i]);
}

void run_host(ARGS) {
  for (size_t i = 0; i < n; ++i)
    y[i] = expf(x[i]);
}

void run_via64(ARGS) {
  for (size_t i = 0; i < n; ++i)
    y[i] = (float)exp((double)x[i]);
}
#else
#error "Select WIDTH=4 (AVX2), 8 (AVX-512) or 16 (controls)"
#endif
