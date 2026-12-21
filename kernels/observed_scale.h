#ifndef AS_IF_OBSERVED_SCALE_H
#define AS_IF_OBSERVED_SCALE_H

// Compute just the coefficient used by as_if_rms_ordered. The intermediate
// mean is private. In addition to the contract of square_mean.h, disable
// contraction. Flags (including from rejected candidates) are unobserved.
#include "square_mean.h"

static inline uint64_t as_if_sum_word(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static inline double as_if_sum_value(uint64_t u) {
    double x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static inline float as_if_mean_scale(float m, float eps) {
    return 1.0f / sqrtf(m + eps);
}

// n is invariant across the batch. Compute its rounded reciprocal once.
// Keep this internal. The caller of the public kernel cannot supply an
// estimate, or use the approximation available under fast-math.
static inline int as_if_try_scale(double sum, uint32_t n, double reciprocal, float eps, float *out) {
    const uint64_t inf = UINT64_C(0x7ff0000000000000);
    if (!n || n > (UINT32_C(1) << 27) || as_if_sum_word(sum) >= inf - (n - 1)) return 0;

    // CastWindow.observe_correct. The two casts can differ, while the
    // coefficients agree. Using only one of them can change the answer.
    const uint64_t p = as_if_sum_word(sum * reciprocal), r = 2 * (uint64_t)n - 1;
    double lo = as_if_sum_value(p > r ? p - r : 0);
    double hi = as_if_sum_value(p + r < inf ? p + r : inf);
#if AS_IF_MEAN_X86
    __m128 m = _mm_cvtpd_ps(_mm_set_pd(hi, lo));
    __m128 s = _mm_div_ps(_mm_set1_ps(1), _mm_sqrt_ps(_mm_add_ps(m, _mm_set1_ps(eps))));
    float a = s[0], b = s[1];
#else
    float a = as_if_mean_scale((float)lo, eps), b = as_if_mean_scale((float)hi, eps);
#endif
    if (a != b) return 0;
    *out = a;
    return 1;
}

// Row-major, contiguous. Both arrays have n*rows elements. They are
// either disjoint or exactly equal. No writes before the final scale.
static inline void as_if_rms_observed(const float *x, float *y, uint32_t n, size_t rows, float eps) {
    if (!n || !rows) return;
    double reciprocal = 1.0 / (double)n;
    for (; rows; --rows, x += n, y += n) {
        float s;
        if (n < 32 || n > (UINT32_C(1) << 27) ||
            !as_if_try_scale(as_if_mean_tree(x, n), n, reciprocal, eps, &s))
            s = as_if_mean_scale(as_if_mean_serial(x, n), eps);
        for (uint32_t i = 0; i < n; i++) y[i] = x[i] * s;
    }
}
#endif
