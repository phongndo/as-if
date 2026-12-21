#include <immintrin.h>
#include <stddef.h>

void staged_baseline(const float *x, float *out, size_t n) {
    for (size_t j = 0; j < n; j += 16)
        _mm512_storeu_ps(
            out + j, _mm512_div_ps(_mm512_set1_ps(1.0f), _mm512_sqrt_ps(_mm512_loadu_ps(x + j))));
}

void inverse_baseline(const float *x, float *out, size_t n) {
    for (size_t j = 0; j < n; j += 16)
        _mm512_storeu_ps(out + j, _mm512_div_ps(_mm512_set1_ps(1.0f), _mm512_loadu_ps(x + j)));
}

void root_baseline(const float *x, float *out, size_t n) {
    for (size_t j = 0; j < n; j += 16)
        _mm512_storeu_ps(out + j, _mm512_sqrt_ps(_mm512_loadu_ps(x + j)));
}
