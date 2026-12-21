#include "exp_methods.h"
#include <immintrin.h>

extern __m256d _ZGVdN4v_exp(__m256d);
extern __m512d _ZGVeN8v_exp(__m512d);
extern float cr_expf(float);

#define ARGS const float *restrict x, float *restrict y, size_t n

void run_core(ARGS) {
  for (size_t i = 0; i < n; ++i)
    y[i] = cr_expf(x[i]);
}

void run_wide4(ARGS) {
  for (size_t i = 0; i < n; i += 4) {
    __m256d v = _mm256_cvtps_pd(_mm_loadu_ps(x + i));
    _mm_storeu_ps(y + i, _mm256_cvtpd_ps(_ZGVdN4v_exp(v)));
  }
}

void run_wide8(ARGS) {
  for (size_t i = 0; i < n; i += 8) {
    __m512d v = _mm512_cvtps_pd(_mm256_loadu_ps(x + i));
    _mm256_storeu_ps(y + i, _mm512_cvtpd_ps(_ZGVeN8v_exp(v)));
  }
}
