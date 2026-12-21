/* One translation unit per arm. Preserve each multiply and add in
 * the normalization workload. Explicit unrolling on both vector arms. */
#include "lift_root.h"
#include <math.h>
#include <stddef.h>

#define NAME1(arm, name) arm##_##name
#define NAME2(arm, name) NAME1(arm, name)
#define FUNCTION(name) NAME2(ARM, name)

#if defined(NATIVE) || defined(DUAL)
static inline __m512 hard(__m512 x) { return _mm512_div_ps(_mm512_set1_ps(1), _mm512_sqrt_ps(x)); }
#endif
#if defined(NATIVE)
#define calc hard
#elif defined(FIXUP) || defined(DUAL)
#define calc asif_staged_fixup
#elif defined(PARTIAL)
#define calc asif_staged_partial
#elif defined(BIAS)
#define calc asif_staged_bias
#elif defined(CHECKED)
#define calc asif_staged_root
#elif defined(POSITIVE)
#define calc asif_staged_positive
#elif defined(LIFT)
#define calc asif_staged_lift
#elif defined(SUBTRACT)
#define calc asif_staged_subtract
#elif defined(SCALE)
#define calc asif_staged_scale
#elif defined(COMBINED)
#define calc asif_staged_combined
#elif defined(ADAPTIVE)
#define calc asif_staged_adaptive
#elif defined(MASKED)
#define calc asif_staged_masked
#elif !defined(SOURCE)
#error "Select an arm"
#endif

#ifdef DUAL
#define SPAN 32
#define MAP(v) (offset ? hard(v) : calc(v))
#else
#define SPAN 16
#define MAP(v) calc(v)
#endif

void FUNCTION(map)(const float *restrict input, float *restrict output, size_t n) {
    size_t i = 0;
#ifndef SOURCE
#pragma clang loop unroll_count(128 / SPAN)
    for (; i + SPAN <= n; i += SPAN) {
#pragma clang loop unroll(full)
        for (size_t offset = 0; offset < SPAN; offset += 16)
            _mm512_storeu_ps(output + i + offset, MAP(_mm512_loadu_ps(input + i + offset)));
    }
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
#pragma clang loop unroll_count(64 / SPAN)
    for (size_t base = 0; base < n; base += SPAN) {
#pragma clang loop unroll(full)
        for (size_t offset = 0; offset < SPAN; offset += 16) {
            size_t i = base + offset;
            __m512 x = _mm512_loadu_ps(input + i);
            __m512 y = _mm512_loadu_ps(input + n + i);
            __m512 z = _mm512_loadu_ps(input + 2 * n + i);
            __m512 r = MAP((x * x + y * y) + z * z);
            _mm512_storeu_ps(output + i, x * r);
            _mm512_storeu_ps(output + n + i, y * r);
            _mm512_storeu_ps(output + 2 * n + i, z * r);
        }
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

#if defined(NATIVE) || defined(PARTIAL) || defined(FIXUP) || defined(DUAL)
void FUNCTION(recip)(const float *restrict input, float *restrict output, size_t n) {
#pragma clang loop unroll_count(128 / SPAN)
    for (size_t base = 0; base < n; base += SPAN) {
#pragma clang loop unroll(full)
        for (size_t offset = 0; offset < SPAN; offset += 16) {
            size_t i = base + offset;
            __m512 x = _mm512_loadu_ps(input + i);
#if defined(NATIVE)
            __m512 r = _mm512_div_ps(_mm512_set1_ps(1.0f), x);
#elif defined(PARTIAL)
            __m512 r = asif_inverse_positive(x);
#elif defined(FIXUP)
            __m512 r = asif_inverse(x);
#else
            __m512 r = offset ? _mm512_div_ps(_mm512_set1_ps(1.0f), x) : asif_inverse(x);
#endif
            _mm512_storeu_ps(output + i, r);
        }
    }
}
#endif


#if defined(NATIVE) || defined(LIFT)
void FUNCTION(root)(const float *restrict in, float *restrict out, size_t n) {
#pragma clang loop unroll_count(8)
    for (size_t i = 0; i < n; i += 16) {
        __m512 x = _mm512_loadu_ps(in + i);
#ifdef NATIVE
        __m512 y = _mm512_sqrt_ps(x);
#else
        __m512 y = asif_sqrt_lift(x);
#endif
        _mm512_storeu_ps(out + i, y);
    }
}
#endif
