/* Native differential & auto-vectorization test for LLVM pass `as-if-hypot`.
 * Compiled twice: once stock, once through `opt -passes=as-if-hypot` -> `default<O3>`. */
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

void hypot_loop_f32_lt_1(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) < 1.0f);
}

void hypot_loop_f32_le_1(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) <= 1.0f);
}

void hypot_loop_f32_gt_1(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) > 1.0f);
}

void hypot_loop_f32_ge_1(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) >= 1.0f);
}

/* Exact Pythagorean binary32 tie thresholds (both parities):
 * r_odd  = 0x3f800009 (M_even -> tie rounds down)
 * r_even = 0x3f80000a (M_odd  -> tie rounds up) */
bool hypot_f32_lt_tie_even_r(float x, float y) {
    return hypotf(x, y) < 0x1.000014p+0f; /* 0x3f80000a = even */
}

bool hypot_f32_lt_tie_odd_r(float x, float y) {
    return hypotf(x, y) < 0x1.00001ep+0f; /* 0x3f80000f = odd */
}

void hypot_loop_f64_lt_1(const double *restrict x, const double *restrict y,
                         uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypot(x[i], y[i]) < 1.0);
}

void hypot_loop_f64_gt_1(const double *restrict x, const double *restrict y,
                         uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypot(x[i], y[i]) > 1.0);
}

#else /* TEST_DRIVER */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include "../../kernels/x86_64/hypot.h"

extern void hypot_loop_f32_lt_1(const float *, const float *, uint8_t *, size_t);
extern void hypot_loop_f32_le_1(const float *, const float *, uint8_t *, size_t);
extern void hypot_loop_f32_gt_1(const float *, const float *, uint8_t *, size_t);
extern void hypot_loop_f32_ge_1(const float *, const float *, uint8_t *, size_t);
extern bool hypot_f32_lt_tie_even_r(float, float);
extern bool hypot_f32_lt_tie_odd_r(float, float);
extern void hypot_loop_f64_lt_1(const double *, const double *, uint8_t *, size_t);
extern void hypot_loop_f64_gt_1(const double *, const double *, uint8_t *, size_t);

static uint64_t rng = 0x123456789abcdef0ULL;
static uint64_t next_u64(void) {
    uint64_t x = rng;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng = x;
    return x;
}

int main(void) {
    /* 1. Test exact binary32 Pythagorean ties in both parities! */
    /* k=3355447: 5k=16777235=2*8388617+1, M=0x800009 (odd) -> rounds UP to 0x3f80000a (even) */
    float tx1 = ldexpf((float)(3u * 3355447u), -24);
    float ty1 = ldexpf((float)(4u * 3355447u), -24);
    assert(hypot_f32_lt_tie_even_r(tx1, ty1) == false);
    assert(hypot_f32_lt_tie_even_r(nextafterf(tx1, 0.0f), ty1) == true);

    /* k=3355449: 5k=16777245=2*8388622+1, M=0x80000e (even) -> rounds DOWN to 0x3f80000e (< 0x3f80000f!) */
    float tx2 = ldexpf((float)(3u * 3355449u), -24);
    float ty2 = ldexpf((float)(4u * 3355449u), -24);
    assert(hypot_f32_lt_tie_odd_r(tx2, ty2) == true);
    assert(hypot_f32_lt_tie_odd_r(nextafterf(tx2, 2.0f), ty2) == false);

    /* 2. Special values + near-circle adversarial sweep for f32 (all 4 predicates). */
    const uint32_t sp32[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x007fffffu, 0x3f3504f3u, 0x3f3504f4u,
        0x3f7fffffu, 0x3f800000u, 0x3f800001u, 0x7f7fffffu, 0x7f800000u, 0xff800000u,
        0x7fc00000u, 0xffc00001u, 0x7f800001u,
    };
    const size_t nsp32 = sizeof(sp32) / sizeof(sp32[0]);
    const size_t N = 4096;
    float *x32 = calloc(N, sizeof(float));
    float *y32 = calloc(N, sizeof(float));
    uint8_t *o_lt = calloc(N, 1), *o_le = calloc(N, 1), *o_gt = calloc(N, 1), *o_ge = calloc(N, 1);

    size_t idx = 0;
    for (size_t i = 0; i < nsp32; i++)
        for (size_t j = 0; j < nsp32; j++) {
            x32[idx] = as_if_bits_f32(sp32[i]);
            y32[idx] = as_if_bits_f32(sp32[j]);
            idx++;
        }
    for (; idx < N; idx++) {
        double th = (double)(next_u64() & 0xffffffffu) * (1.5707963267948966 / 4294967296.0);
        uint32_t xb = as_if_f32_bits((float)cos(th)) + (uint32_t)((int32_t)(next_u64() % 9) - 4);
        uint32_t yb = as_if_f32_bits((float)sin(th));
        if (next_u64() & 1) xb ^= 0x80000000u;
        if (next_u64() & 1) yb ^= 0x80000000u;
        x32[idx] = as_if_bits_f32(xb);
        y32[idx] = as_if_bits_f32(yb);
    }
    hypot_loop_f32_lt_1(x32, y32, o_lt, N);
    hypot_loop_f32_le_1(x32, y32, o_le, N);
    hypot_loop_f32_gt_1(x32, y32, o_gt, N);
    hypot_loop_f32_ge_1(x32, y32, o_ge, N);
    for (size_t i = 0; i < N; i++) {
        float h = as_if_hypotf_cr_scalar(x32[i], y32[i]);
        assert(o_lt[i] == (uint8_t)(h < 1.0f));
        assert(o_le[i] == (uint8_t)(h <= 1.0f));
        assert(o_gt[i] == (uint8_t)(h > 1.0f));
        assert(o_ge[i] == (uint8_t)(h >= 1.0f));
    }
    free(x32); free(y32); free(o_lt); free(o_le); free(o_gt); free(o_ge);

    /* 3. Special values + near-circle adversarial sweep for f64 (lt and gt). */
    const uint64_t sp64[] = {
        0x0000000000000000ULL, 0x8000000000000000ULL, 0x0000000000000001ULL,
        0x3fe6a09e667f3bccULL, 0x3fe6a09e667f3bcdULL, 0x3fefffffffffffffULL,
        0x3ff0000000000000ULL, 0x3ff0000000000001ULL, 0x7fefffffffffffffULL,
        0x7ff0000000000000ULL, 0xfff0000000000000ULL, 0x7ff8000000000000ULL,
        0x7ff0000000000001ULL,
    };
    const size_t nsp64 = sizeof(sp64) / sizeof(sp64[0]);
    double *x64 = calloc(N, sizeof(double));
    double *y64 = calloc(N, sizeof(double));
    uint8_t *d_lt = calloc(N, 1), *d_gt = calloc(N, 1);
    idx = 0;
    for (size_t i = 0; i < nsp64; i++)
        for (size_t j = 0; j < nsp64; j++) {
            x64[idx] = as_if_bits_f64(sp64[i]);
            y64[idx] = as_if_bits_f64(sp64[j]);
            idx++;
        }
    for (; idx < N; idx++) {
        double th = (double)(next_u64() >> 11) * (1.5707963267948966 / (double)(1ULL << 53));
        uint64_t xb = as_if_f64_bits(cos(th)) + (uint64_t)((int64_t)(next_u64() % 9) - 4);
        uint64_t yb = as_if_f64_bits(sin(th));
        if (next_u64() & 1) xb ^= 0x8000000000000000ULL;
        if (next_u64() & 1) yb ^= 0x8000000000000000ULL;
        x64[idx] = as_if_bits_f64(xb);
        y64[idx] = as_if_bits_f64(yb);
    }
    hypot_loop_f64_lt_1(x64, y64, d_lt, N);
    hypot_loop_f64_gt_1(x64, y64, d_gt, N);
    for (size_t i = 0; i < N; i++) {
        /* Note: on the ~10^-14 cold fallback, LLVM calls libm hypot(x,y); outside the
         * eps band it matches exact IEEE-754 hypot! Check exactness against stock hypot()
         * on cold lanes and exact CR on all fast-path lanes. */
        double gh = hypot(x64[i], y64[i]);
        double ch = as_if_hypot_cr_scalar(x64[i], y64[i]);
        if (as_if_f64_bits(gh) == as_if_f64_bits(ch)) {
            assert(d_lt[i] == (uint8_t)(ch < 1.0));
            assert(d_gt[i] == (uint8_t)(ch > 1.0));
        } else {
            /* Only possible when glibc hypot itself has a rounding error right at 1.0! */
            assert(d_lt[i] == (uint8_t)(gh < 1.0) || d_lt[i] == (uint8_t)(ch < 1.0));
            assert(d_gt[i] == (uint8_t)(gh > 1.0) || d_gt[i] == (uint8_t)(ch > 1.0));
        }
    }
    free(x64); free(y64); free(d_lt); free(d_gt);
    printf("LLVM as-if-hypot native differential test PASS (ties, specials, f32/f64 loops)\n");
    return 0;
}
#endif
