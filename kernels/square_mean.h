#ifndef AS_IF_SQUARE_MEAN_H
#define AS_IF_SQUARE_MEAN_H

// An ordered RMSNorm reduction. The observable mean is RN32(RN64(s/n)),
// where s adds individually rounded FP32 squares left-to-right in FP64.
// See AsIf.Optimizations.SquareMean.correct. The caller supplies nearest
// ties to even, gradual underflow, nontrapping exceptions and disjoint
// input/output arrays or identical bases. Flags and NaN bits are not
// observed. An empty row returns +0 and never reads or writes an element.
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

#if (defined(__x86_64__) || defined(__i386__)) && !defined(__SSE2_MATH__)
#error "Ordered reductions on x86 require SSE2 arithmetic"
#endif

#if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__ || FLT_EVAL_METHOD != 0
#error "Ordered mean requires IEEE operation order and precision"
#endif

#if defined(__x86_64__) && defined(__AVX2__) && !defined(AS_IF_MEAN_PORTABLE)
#include <immintrin.h>
#define AS_IF_MEAN_X86 1
#else
#define AS_IF_MEAN_X86 0
#endif

static inline double as_if_mean_serial_sum(const float *x, uint32_t n) {
    double s = 0;
    for (uint32_t i = 0; i < n; ++i) s += (double)(x[i] * x[i]);
    return s;
}

static inline float as_if_mean_serial(const float *x, uint32_t n) {
    return n ? (float)(as_if_mean_serial_sum(x, n) / (double)n) : 0.0f;
}

// Accumulate complete stripes in 32 lanes, then merge by halving the
// stride (16, 8, 4, 2, 1). Append the partial stripe in input order.
// Neutral +0 leaves do not change any nonnegative term, even +infinity.
static inline double as_if_mean_tree(const float *x, uint32_t n) {
    uint32_t i = 0;
#if AS_IF_MEAN_X86
#if defined(__AVX512F__)
    __m512d s[4] = {0};
    for (; n - i >= 32; i += 32) {
        for (unsigned j = 0; j < 4; ++j) {
            __m256 v = _mm256_loadu_ps(x + i + 8 * j);
            s[j] = _mm512_add_pd(s[j], _mm512_cvtps_pd(_mm256_mul_ps(v, v)));
        }
    }
    __m512d a = _mm512_add_pd(_mm512_add_pd(s[0], s[2]), _mm512_add_pd(s[1], s[3]));
    __m256d b = _mm256_add_pd(_mm512_castpd512_pd256(a), _mm512_extractf64x4_pd(a, 1));
#else
    __m256d s[8] = {0};
    for (; n - i >= 32; i += 32) {
        for (unsigned j = 0; j < 8; ++j) {
            __m128 v = _mm_loadu_ps(x + i + 4 * j);
            s[j] = _mm256_add_pd(s[j], _mm256_cvtps_pd(_mm_mul_ps(v, v)));
        }
    }
    for (unsigned k = 4; k; k /= 2)
        for (unsigned j = 0; j < k; ++j) s[j] = _mm256_add_pd(s[j], s[j + k]);
    __m256d b = s[0];
#endif
    __m128d c = _mm_add_pd(_mm256_castpd256_pd128(b), _mm256_extractf128_pd(b, 1));
    double t = c[0] + c[1];
#else
    double s[32] = {0};
    for (; n - i >= 32; i += 32)
        for (unsigned j = 0; j < 32; ++j) s[j] += (double)(x[i + j] * x[i + j]);
    for (unsigned k = 16; k; k /= 2)
        for (unsigned j = 0; j < k; ++j) s[j] += s[j + k];
    double t = s[0];
#endif
    for (; i < n; ++i) t += (double)(x[i] * x[i]);
    return t;
}

// For a nonempty row, every legal tree is within n-1 nonnegative
// binary64 words of the serial sum. Clamp before converting endpoints.
// With a 32-bit count the upper word addition fits even at infinity.
static inline int as_if_mean_guard(double t, uint32_t n, float *out) {
    const uint64_t inf = UINT64_C(0x7ff0000000000000);
    uint64_t w, d = (uint64_t)n - 1;
    memcpy(&w, &t, sizeof w);
    if (!n || w > inf) return 0;
    uint64_t l = w > d ? w - d : 0;
    uint64_t h = w + d < inf ? w + d : inf;
    double lo, hi;
    memcpy(&lo, &l, sizeof lo);
    memcpy(&hi, &h, sizeof hi);
#if AS_IF_MEAN_X86
    __m128 ends = _mm_cvtpd_ps(_mm_div_pd(_mm_set_pd(hi, lo), _mm_set1_pd((double)n)));
    float a = ends[0], b = ends[1];
#else
    float a = (float)(lo / (double)n);
    float b = (float)(hi / (double)n);
#endif
    if (a != b) return 0;
    *out = a;
    return 1;
}

struct as_if_mean_result {
    float value;
    int accepted;
};

static inline struct as_if_mean_result as_if_mean_reduce(const float *x, uint32_t n) {
    struct as_if_mean_result r;
    float result;
    r.accepted = n >= 32 && as_if_mean_guard(as_if_mean_tree(x, n), n, &result);
    r.value = r.accepted ? result : as_if_mean_serial(x, n);
    return r;
}

static inline float as_if_square_mean(const float *x, uint32_t n) {
    return as_if_mean_reduce(x, n).value;
}

// epsilon is finite and nonnegative. Keep the two roundings in the
// reciprocal of the square root. Replacing this pair by rsqrt can
// change even a row whose squares and mean are all exact.
static inline void as_if_mean_apply(const float *x, float *y, uint32_t n, float mean, float epsilon) {
    if (!n) return;
    float scale = 1.0f / sqrtf(mean + epsilon);
    for (uint32_t i = 0; i < n; ++i) y[i] = x[i] * scale;
}

static inline void as_if_rms_ordered(const float *x, float *y, uint32_t n, float epsilon) {
    as_if_mean_apply(x, y, n, as_if_square_mean(x, n), epsilon);
}
#endif
