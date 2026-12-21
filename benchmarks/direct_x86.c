/* Compare single-rounding algorithms on whole vectors. The caller
 * supplies positive finite root operands, all normal on the reduced
 * paths and on the 8-wide unscaled path. MXCSR is checked by inputs().
 * No implicit multiply-add contraction. See direct-x86-plan.md. */
#include "direct_root.h"
#include <math.h>

#define TAG1(arm, name) arm##_##name
#define TAG(arm, name) TAG1(arm, name)
#define FN(name) TAG(ARM, name)

#if defined(LEGACY) || defined(CORE)
#ifdef LEGACY
#include "rsqrt_cr.h"
#else
extern float cr_rsqrtf(float);
#endif
void FN(map)(const float *restrict in, float *restrict out, size_t n) {
#ifdef LEGACY
    as_if_rsqrtf_cr_avx512(out, in, n);
#else
    for (size_t i = 0; i < n; ++i)
        out[i] = cr_rsqrtf(in[i]);
#endif
}

#else

#if defined(SOURCE)
typedef float V;
enum { W = 1 };
static inline V load(const float *p) { return *p; }
static inline void store(float *p, V x) { *p = x; }
static inline V broadcast(float x) { return x; }
#define madd fmaf
static inline V root(V x) { return (float)(1.0 / sqrt((double)x)); }

#elif defined(__AVX512F__)
typedef __m512 V;
enum { W = 16 };
#define load _mm512_loadu_ps
#define store _mm512_storeu_ps
#define broadcast _mm512_set1_ps
#define madd _mm512_fmadd_ps
#if defined(SERIAL) || defined(PARALLEL)
static inline __m256 wide(__m256 v) {
    __m512d x = _mm512_cvtps_pd(v);
    __m512d y = _mm512_sqrt_pd(x), one = _mm512_set1_pd(1);
#if defined(PARALLEL)
    return _mm512_cvtpd_ps(y * (one / x));
#else
    return _mm512_cvtpd_ps(one / y);
#endif
}
static inline V root(V x) {
    __m256 lo = wide(_mm512_castps512_ps256(x)), hi = wide(_mm512_extractf32x8_ps(x, 1));
    return _mm512_insertf32x8(_mm512_castps256_ps512(lo), hi, 1);
}
#elif defined(REDUCED)
#define root asif_direct_normal16
#elif defined(UNSCALED)
#define root asif_unscaled_positive16
#elif defined(WRAPPED)
#define root asif_unscaled16
#elif defined(OLDER)
#define root asif_direct16
#endif

#else
typedef __m256 V;
enum { W = 8 };
#define load _mm256_loadu_ps
#define store _mm256_storeu_ps
#define broadcast _mm256_set1_ps
#define madd _mm256_fmadd_ps
#if defined(SERIAL) || defined(PARALLEL)
static inline __m128 wide(__m128 v) {
    __m256d x = _mm256_cvtps_pd(v);
    __m256d y = _mm256_sqrt_pd(x), one = _mm256_set1_pd(1);
#if defined(PARALLEL)
    return _mm256_cvtpd_ps(y * (one / x));
#else
    return _mm256_cvtpd_ps(one / y);
#endif
}
static inline V root(V x) {
    __m128 lo = wide(_mm256_castps256_ps128(x)), hi = wide(_mm256_extractf128_ps(x, 1));
    return _mm256_insertf128_ps(_mm256_castps128_ps256(lo), hi, 1);
}
#elif defined(REDUCED)
#define root asif_direct_normal8
#elif defined(UNSCALED)
#define root asif_unscaled_normal8
#elif defined(WRAPPED)
#define root asif_unscaled8
#elif defined(CONVERTED)
#define root asif_converted8
#elif defined(SUBTRACTED)
#define root asif_subtracted8
#elif defined(OLDER)
#define root asif_direct8
#endif
#endif

void FN(map)(const float *restrict in, float *restrict out, size_t n) {
#ifndef SOURCE
#pragma clang loop unroll_count(8)
#endif
    for (size_t i = 0; i < n; i += W)
        store(out + i, root(load(in + i)));
}

void FN(depend)(const float *restrict in, float *restrict out, size_t n) {
    V state[16 / W];
    for (int j = 0; j < 16 / W; ++j)
        state[j] = broadcast(1);
    for (size_t i = 0; i < n; i += 16) {
#pragma clang loop unroll(full)
        for (int j = 0; j < 16 / W; ++j)
            state[j] = root(state[j] + load(in + i + W * j));
    }
    for (int j = 0; j < 16 / W; ++j)
        store(out + W * j, state[j]);
}

void FN(normalize)(const float *restrict in, float *restrict out, size_t n) {
#ifndef SOURCE
#pragma clang loop unroll_count(4)
#endif
    for (size_t i = 0; i < n; i += W) {
        V x = load(in + i), y = load(in + n + i), z = load(in + 2 * n + i);
        V r = root((x * x + y * y) + z * z);
        store(out + i, x * r);
        store(out + n + i, y * r);
        store(out + 2 * n + i, z * r);
    }
}

// SIMD lanes are targets. A target visits all sources in increasing
// order. The input consists of contiguous x, y, z and mass planes.
void FN(force)(const float *restrict in, float *restrict out, size_t n) {
    for (size_t i = 0; i < n; i += W) {
        V a = load(in + i), b = load(in + n + i), c = load(in + 2 * n + i);
        V sx = broadcast(0), sy = broadcast(0), sz = broadcast(0);
#ifndef SOURCE
#pragma clang loop unroll_count(4)
#endif
        for (size_t j = 0; j < n; ++j) {
            V x = broadcast(in[j]) - a;
            V y = broadcast(in[n + j]) - b;
            V z = broadcast(in[2 * n + j]) - c;
            V d = madd(z, z, broadcast(0x1p-12f));
            d = madd(y, y, d);
            d = madd(x, x, d);
            V r = root(d);
            V s = broadcast(in[3 * n + j]) * (r * (r * r));
            sx = madd(x, s, sx);
            sy = madd(y, s, sy);
            sz = madd(z, s, sz);
        }
        store(out + i, sx);
        store(out + n + i, sy);
        store(out + 2 * n + i, sz);
    }
}
#endif
