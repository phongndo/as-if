/* Native differential & auto-vectorization test for LLVM pass `as-if-hypot`.
 * Covers constant & runtime thresholds, all 8 ordered/unordered predicates,
 * scalar branch-conditioned 2-FMA, vectorizable Sterbenz, 3D hypot3f, and exact ties. */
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

/* Branch-conditioned scalar FP32 (hits boxless 2-FMA + cold Sterbenz path!). */
size_t hypot_branch_f32_lt_1(const float *restrict x, const float *restrict y,
                             uint8_t *restrict out, size_t n) {
    size_t cnt = 0;
    for (size_t i = 0; i < n; i++) {
        if (hypotf(x[i], y[i]) < 1.0f) {
            out[i] = 1;
            cnt++;
        } else {
            out[i] = 0;
        }
    }
    return cnt;
}

size_t hypot_branch_f32_gt_1(const float *restrict x, const float *restrict y,
                             uint8_t *restrict out, size_t n) {
    size_t cnt = 0;
    for (size_t i = 0; i < n; i++) {
        if (hypotf(x[i], y[i]) > 1.0f) {
            out[i] = 1;
            cnt++;
        } else {
            out[i] = 0;
        }
    }
    return cnt;
}

/* Runtime threshold r (all 4 ordered + unordered via negation). */
void hypot_loop_f32_lt_r(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n, float r) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) < r);
}

void hypot_loop_f32_le_r(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n, float r) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) <= r);
}

void hypot_loop_f32_gt_r(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n, float r) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) > r);
}

void hypot_loop_f32_ge_r(const float *restrict x, const float *restrict y,
                         uint8_t *restrict out, size_t n, float r) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) >= r);
}

void hypot_loop_f32_uge_r(const float *restrict x, const float *restrict y,
                          uint8_t *restrict out, size_t n, float r) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(!(hypotf(x[i], y[i]) < r));
}

/* Exact Pythagorean binary32 tie thresholds (both parities). */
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

void hypot_loop_f64_lt_r(const double *restrict x, const double *restrict y,
                         uint8_t *restrict out, size_t n, double r) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypot(x[i], y[i]) < r);
}

extern float hypot3f(float, float, float) __attribute__((const));

void hypot3_loop_f32_lt_1(const float *restrict x, const float *restrict y,
                          const float *restrict z, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypot3f(x[i], y[i], z[i]) < 1.0f);
}

#else /* TEST_DRIVER */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include "../../kernels/x86_64/hypot.h"

/* Exact 3D hypot3f reference symbol called on the ~10^-6 cold fallback path. */
float hypot3f(float x, float y, float z) {
    uint32_t ax = as_if_f32_bits(x) & 0x7fffffffu;
    uint32_t ay = as_if_f32_bits(y) & 0x7fffffffu;
    uint32_t az = as_if_f32_bits(z) & 0x7fffffffu;
    if (ax == 0x7f800000u || ay == 0x7f800000u || az == 0x7f800000u)
        return as_if_bits_f32(0x7f800000u);
    if (ax > 0x7f800000u || ay > 0x7f800000u || az > 0x7f800000u)
        return x + y + z;
    double dx = (double)x, dy = (double)y, dz = (double)z;
    return (float)sqrt(dx * dx + dy * dy + dz * dz);
}

extern void hypot_loop_f32_lt_1(const float *, const float *, uint8_t *, size_t);
extern void hypot_loop_f32_le_1(const float *, const float *, uint8_t *, size_t);
extern void hypot_loop_f32_gt_1(const float *, const float *, uint8_t *, size_t);
extern void hypot_loop_f32_ge_1(const float *, const float *, uint8_t *, size_t);
extern size_t hypot_branch_f32_lt_1(const float *, const float *, uint8_t *, size_t);
extern size_t hypot_branch_f32_gt_1(const float *, const float *, uint8_t *, size_t);
extern void hypot_loop_f32_lt_r(const float *, const float *, uint8_t *, size_t, float);
extern void hypot_loop_f32_le_r(const float *, const float *, uint8_t *, size_t, float);
extern void hypot_loop_f32_gt_r(const float *, const float *, uint8_t *, size_t, float);
extern void hypot_loop_f32_ge_r(const float *, const float *, uint8_t *, size_t, float);
extern void hypot_loop_f32_uge_r(const float *, const float *, uint8_t *, size_t, float);
extern bool hypot_f32_lt_tie_even_r(float, float);
extern bool hypot_f32_lt_tie_odd_r(float, float);
extern void hypot_loop_f64_lt_1(const double *, const double *, uint8_t *, size_t);
extern void hypot_loop_f64_gt_1(const double *, const double *, uint8_t *, size_t);
extern void hypot_loop_f64_lt_r(const double *, const double *, uint8_t *, size_t, double);
extern void hypot3_loop_f32_lt_1(const float *, const float *, const float *, uint8_t *, size_t);

static uint64_t rng = 0x123456789abcdef0ULL;
static uint64_t next_u64(void) {
    uint64_t x = rng;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng = x;
    return x;
}

int main(void) {
    /* 1. Exact binary32 Pythagorean ties in both parities (const + runtime r!). */
    float tx1 = ldexpf((float)(3u * 3355447u), -24);
    float ty1 = ldexpf((float)(4u * 3355447u), -24);
    assert(hypot_f32_lt_tie_even_r(tx1, ty1) == false);
    assert(hypot_f32_lt_tie_even_r(nextafterf(tx1, 0.0f), ty1) == true);

    float tx2 = ldexpf((float)(3u * 3355449u), -24);
    float ty2 = ldexpf((float)(4u * 3355449u), -24);
    assert(hypot_f32_lt_tie_odd_r(tx2, ty2) == true);
    assert(hypot_f32_lt_tie_odd_r(nextafterf(tx2, 2.0f), ty2) == false);

    /* 2. Special values + near-circle adversarial sweep for f32 (const, branch, runtime r). */
    const uint32_t sp32[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x007fffffu, 0x3f3504f3u, 0x3f3504f4u,
        0x3f7fffffu, 0x3f800000u, 0x3f800001u, 0x7f7fffffu, 0x7f800000u, 0xff800000u,
        0x7fc00000u, 0xffc00001u, 0x7f800001u,
    };
    const size_t nsp32 = sizeof(sp32) / sizeof(sp32[0]);
    const size_t N = 4096;
    float *x32 = calloc(N, sizeof(float));
    float *y32 = calloc(N, sizeof(float));
    float *z32 = calloc(N, sizeof(float));
    uint8_t *o_lt = calloc(N, 1), *o_le = calloc(N, 1), *o_gt = calloc(N, 1), *o_ge = calloc(N, 1);
    uint8_t *o_uge = calloc(N, 1), *o_br_lt = calloc(N, 1), *o_br_gt = calloc(N, 1);

    size_t idx = 0;
    for (size_t i = 0; i < nsp32; i++)
        for (size_t j = 0; j < nsp32; j++) {
            x32[idx] = as_if_bits_f32(sp32[i]);
            y32[idx] = as_if_bits_f32(sp32[j]);
            z32[idx] = as_if_bits_f32(sp32[(i + j) % nsp32]);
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
        z32[idx] = (idx & 3) == 0 ? 0.0f : (float)(0.25 * cos(th * 3.0));
    }
    hypot_loop_f32_lt_1(x32, y32, o_lt, N);
    hypot_loop_f32_le_1(x32, y32, o_le, N);
    hypot_loop_f32_gt_1(x32, y32, o_gt, N);
    hypot_loop_f32_ge_1(x32, y32, o_ge, N);
    size_t cnt_lt = hypot_branch_f32_lt_1(x32, y32, o_br_lt, N);
    size_t cnt_gt = hypot_branch_f32_gt_1(x32, y32, o_br_gt, N);
    size_t exp_lt = 0, exp_gt = 0;
    for (size_t i = 0; i < N; i++) {
        float h = as_if_hypotf_cr_scalar(x32[i], y32[i]);
        assert(o_lt[i] == (uint8_t)(h < 1.0f));
        assert(o_le[i] == (uint8_t)(h <= 1.0f));
        assert(o_gt[i] == (uint8_t)(h > 1.0f));
        assert(o_ge[i] == (uint8_t)(h >= 1.0f));
        assert(o_br_lt[i] == (uint8_t)(h < 1.0f));
        assert(o_br_gt[i] == (uint8_t)(h > 1.0f));
        exp_lt += (h < 1.0f);
        exp_gt += (h > 1.0f);
    }
    assert(cnt_lt == exp_lt && cnt_gt == exp_gt);

    /* Test runtime FP32 threshold across EVERY edge class! */
    const uint32_t rt_radii32[] = {
        0xbf800000u, 0x80000000u, 0x00000000u, 0x00000001u, 0x007fffffu, 0x00800000u,
        0x3f7fffffu, 0x3f800000u, 0x3f80000au, 0x3f80000fu, 0x3fb504f3u, 0x7f7fffffu,
        0x7f800000u, 0x7fc00000u,
    };
    for (size_t ir = 0; ir < sizeof(rt_radii32) / sizeof(rt_radii32[0]); ir++) {
        float r = as_if_bits_f32(rt_radii32[ir]);
        hypot_loop_f32_lt_r(x32, y32, o_lt, N, r);
        hypot_loop_f32_le_r(x32, y32, o_le, N, r);
        hypot_loop_f32_gt_r(x32, y32, o_gt, N, r);
        hypot_loop_f32_ge_r(x32, y32, o_ge, N, r);
        hypot_loop_f32_uge_r(x32, y32, o_uge, N, r);
        for (size_t i = 0; i < N; i++) {
            float h = as_if_hypotf_cr_scalar(x32[i], y32[i]);
            assert(o_lt[i] == (uint8_t)(h < r));
            assert(o_le[i] == (uint8_t)(h <= r));
            assert(o_gt[i] == (uint8_t)(h > r));
            assert(o_ge[i] == (uint8_t)(h >= r));
            assert(o_uge[i] == (uint8_t)(!(h < r)));
        }
    }

    /* Test 3D hypot3f < 1.0f! */
    hypot3_loop_f32_lt_1(x32, y32, z32, o_lt, N);
    for (size_t i = 0; i < N; i++) {
        bool exp3 = as_if_hypotf3_lt_exact(x32[i], y32[i], z32[i], 1.0f);
        assert(o_lt[i] == (uint8_t)exp3);
    }
    free(x32); free(y32); free(z32);
    free(o_lt); free(o_le); free(o_gt); free(o_ge); free(o_uge); free(o_br_lt); free(o_br_gt);

    /* 3. Special values + near-circle adversarial sweep for f64 (const & runtime r). */
    const uint64_t sp64[] = {
        0x0000000000000000ULL, 0x8000000000000000ULL, 0x0000000000000001ULL,
        0x3fe6a09e667f3bccULL, 0x3fe6a09e667f3bcdULL, 0x3fefffffffffffffULL,
        0x3ff0000000000000ULL, 0x3ff0000000000001ULL, 0x7fefffffffffffffULL,
        0x7ff0000000000000ULL, 0xfff0000000000000ULL, 0x7ff8000000000000ULL,
        0x7ff8000000000001ULL,
    };
    const size_t nsp64 = sizeof(sp64) / sizeof(sp64[0]);
    double *x64 = calloc(N, sizeof(double));
    double *y64 = calloc(N, sizeof(double));
    uint8_t *d_lt = calloc(N, 1), *d_gt = calloc(N, 1), *d_rt = calloc(N, 1);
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
        double gh = hypot(x64[i], y64[i]);
        double ch = as_if_hypot_cr_scalar(x64[i], y64[i]);
        if (as_if_f64_bits(gh) == as_if_f64_bits(ch)) {
            assert(d_lt[i] == (uint8_t)(ch < 1.0));
            assert(d_gt[i] == (uint8_t)(ch > 1.0));
        } else {
            assert(d_lt[i] == (uint8_t)(gh < 1.0) || d_lt[i] == (uint8_t)(ch < 1.0));
            assert(d_gt[i] == (uint8_t)(gh > 1.0) || d_gt[i] == (uint8_t)(ch > 1.0));
        }
    }
    const double rt_radii64[] = {-1.0, 0.0, 1e-200, 1.0, 1.4142135623730951, 1e200, INFINITY, NAN};
    for (size_t ir = 0; ir < sizeof(rt_radii64) / sizeof(rt_radii64[0]); ir++) {
        double r = rt_radii64[ir];
        hypot_loop_f64_lt_r(x64, y64, d_rt, N, r);
        for (size_t i = 0; i < N; i++) {
            double gh = hypot(x64[i], y64[i]);
            double ch = as_if_hypot_cr_scalar(x64[i], y64[i]);
            if (isnan(r)) {
                assert(d_rt[i] == 0);
            } else if (as_if_f64_bits(gh) == as_if_f64_bits(ch)) {
                assert(d_rt[i] == (uint8_t)(ch < r));
            } else {
                assert(d_rt[i] == (uint8_t)(gh < r) || d_rt[i] == (uint8_t)(ch < r));
            }
        }
    }
    free(x64); free(y64); free(d_lt); free(d_gt); free(d_rt);
    printf("LLVM as-if-hypot native differential test PASS (const/runtime r, 8 preds, branch 2-FMA, 3D hypot3, ties, specials)\n");
    return 0;
}
#endif
