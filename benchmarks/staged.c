/* One translation unit per arm. Preserve each multiply and add in
 * the normalization workload. Explicit unrolling on both vector arms. */
#include "staged_root.h"
#include <math.h>
#include <stddef.h>

#define NAME1(arm, name) arm##_##name
#define NAME2(arm, name) NAME1(arm, name)
#define FUNCTION(name) NAME2(ARM, name)

#if defined(NATIVE)
static inline __m512 calc(__m512 x) { return _mm512_div_ps(_mm512_set1_ps(1), _mm512_sqrt_ps(x)); }
#elif defined(CHECKED)
#define calc asif_staged_root
#elif defined(POSITIVE)
#define calc asif_staged_positive
#elif !defined(SOURCE)
#error "Select an arm"
#endif

void FUNCTION(map)(const float *restrict input, float *restrict output, size_t n) {
    size_t i = 0;
#ifndef SOURCE
#pragma clang loop unroll_count(8)
    for (; i + 16 <= n; i += 16)
        _mm512_storeu_ps(output + i, calc(_mm512_loadu_ps(input + i)));
#endif
    for (; i < n; ++i)
        output[i] = 1.0f / sqrtf(input[i]);
}

#ifndef SOURCE
void FUNCTION(depend)(const float *restrict input, float *restrict output, size_t n) {
    __m512 t = _mm512_set1_ps(1);
    for (size_t i = 0; i < n; i += 16)
        t = calc(_mm512_add_ps(t, _mm512_loadu_ps(input + i)));
    _mm512_storeu_ps(output, t);
}
#endif

void FUNCTION(normalize)(const float *restrict input, float *restrict output, size_t n) {
#ifndef SOURCE
#pragma clang loop unroll_count(4)
    for (size_t i = 0; i < n; i += 16) {
        __m512 x = _mm512_loadu_ps(input + i);
        __m512 y = _mm512_loadu_ps(input + n + i);
        __m512 z = _mm512_loadu_ps(input + 2 * n + i);
        __m512 r = calc((x * x + y * y) + z * z);
        _mm512_storeu_ps(output + i, x * r);
        _mm512_storeu_ps(output + n + i, y * r);
        _mm512_storeu_ps(output + 2 * n + i, z * r);
    }
#else
    for (size_t i = 0; i < n; ++i) {
        float x = input[i], y = input[n + i], z = input[2 * n + i];
        float r = 1.0f / sqrtf((x * x + y * y) + z * z);
        output[i] = x * r;
        output[n + i] = y * r;
        output[2 * n + i] = z * r;
    }
#endif
}
