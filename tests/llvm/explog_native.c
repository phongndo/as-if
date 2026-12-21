/* Sample the generated explog comparisons on a grid of arguments
 * and boundary neighborhoods. Elementary operations use MPFR. Composed
 * expressions retain individual target-format additions and divisions. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef BUILD_KERNELS

int opt_expf_lt_half(float x)   { return expf(x) < 0.5f; }
int opt_expf_le_half(float x)   { return expf(x) <= 0.5f; }
int opt_expf_gt_half(float x)   { return expf(x) > 0.5f; }
int opt_expf_ge_half(float x)   { return expf(x) >= 0.5f; }
int opt_expf_le_zero(float x)   { return expf(x) <= 0.0f; }
int opt_expf_lt_inf(float x)    { return expf(x) < INFINITY; }
int opt_exp2f_lt_three(float x) { return exp2f(x) < 3.0f; }
int opt_exp2f_le_eight(float x) { return exp2f(x) <= 8.0f; }
int opt_logf_lt_neg1(float x)   { return logf(x) < -1.0f; }
int opt_logf_le_neg1(float x)   { return logf(x) <= -1.0f; }
int opt_logf_gt_neg1(float x)   { return logf(x) > -1.0f; }
int opt_logf_ge_zero(float x)   { return logf(x) >= 0.0f; }
int opt_log2f_lt_three(float x) { return log2f(x) < 3.0f; }
int opt_log2f_ge_three(float x) { return log2f(x) >= 3.0f; }
int opt_exp_gt_half(double x)   { return exp(x) > 0.5; }
int opt_exp_lt_one(double x)    { return exp(x) < 1.0; }
int opt_log_lt_neg1(double x)   { return log(x) < -1.0; }
int opt_log_gt_neg1(double x)   { return log(x) > -1.0; }
int opt_exp2_le_eight(double x) { return exp2(x) <= 8.0; }
int opt_log2_ge_three(double x) { return log2(x) >= 3.0; }

#else

extern int opt_expf_lt_half(float x);
extern int opt_expf_le_half(float x);
extern int opt_expf_gt_half(float x);
extern int opt_expf_ge_half(float x);
extern int opt_expf_le_zero(float x);
extern int opt_expf_lt_inf(float x);
extern int opt_exp2f_lt_three(float x);
extern int opt_exp2f_le_eight(float x);
extern int opt_logf_lt_neg1(float x);
extern int opt_logf_le_neg1(float x);
extern int opt_logf_gt_neg1(float x);
extern int opt_logf_ge_zero(float x);
extern int opt_log2f_lt_three(float x);
extern int opt_log2f_ge_three(float x);
extern int opt_exp_gt_half(double x);
extern int opt_exp_lt_one(double x);
extern int opt_log_lt_neg1(double x);
extern int opt_log_gt_neg1(double x);
extern int opt_exp2_le_eight(double x);
extern int opt_log2_ge_three(double x);

static float u32_f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static uint32_t f32_u32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static double u64_f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static uint64_t f64_u64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }

#include "rounded.h"

static uint64_t checked = 0;

static void check_f32(const char *name, int got, int want, float x) {
    checked++;
    if (got != want) {
        fprintf(stderr, "MISMATCH %s(0x%08x = %.9g): got=%d want=%d\n",
                name, f32_u32(x), (double)x, got, want);
        exit(1);
    }
}

static void check_f64(const char *name, int got, int want, double x) {
    checked++;
    if (got != want) {
        fprintf(stderr, "MISMATCH %s(0x%016llx = %.17g): got=%d want=%d\n",
                name, (unsigned long long)f64_u64(x), x, got, want);
        exit(1);
    }
}

static void test_f32_point(float x) {
    float ex = (float)rounded(mpfr_exp, x, 1);
    float e2 = (float)rounded(mpfr_exp2, x, 1);
    float lx = (float)rounded(mpfr_log, x, 1);
    float l2 = (float)rounded(mpfr_log2, x, 1);
    check_f32("expf<0.5",  opt_expf_lt_half(x),   ex < 0.5f, x);
    check_f32("expf<=0.5", opt_expf_le_half(x),   ex <= 0.5f, x);
    check_f32("expf>0.5",  opt_expf_gt_half(x),   ex > 0.5f, x);
    check_f32("expf>=0.5", opt_expf_ge_half(x),   ex >= 0.5f, x);
    check_f32("expf<=0",   opt_expf_le_zero(x),   ex <= 0.0f, x);
    check_f32("expf<Inf",  opt_expf_lt_inf(x),    ex < INFINITY, x);
    check_f32("exp2f<3",   opt_exp2f_lt_three(x), e2 < 3.0f, x);
    check_f32("exp2f<=8",  opt_exp2f_le_eight(x), e2 <= 8.0f, x);
    check_f32("logf<-1",   opt_logf_lt_neg1(x),   lx < -1.0f, x);
    check_f32("logf<=-1",  opt_logf_le_neg1(x),   lx <= -1.0f, x);
    check_f32("logf>-1",   opt_logf_gt_neg1(x),   lx > -1.0f, x);
    check_f32("logf>=0",   opt_logf_ge_zero(x),   lx >= 0.0f, x);
    check_f32("log2f<3",   opt_log2f_lt_three(x), l2 < 3.0f, x);
    check_f32("log2f>=3",  opt_log2f_ge_three(x), l2 >= 3.0f, x);
}

static void test_f64_point(double x) {
    double ex = rounded(mpfr_exp, x, 0);
    double e2 = rounded(mpfr_exp2, x, 0);
    double lx = rounded(mpfr_log, x, 0);
    double l2 = rounded(mpfr_log2, x, 0);
    check_f64("exp>0.5",  opt_exp_gt_half(x),   ex > 0.5, x);
    check_f64("exp<1 analytic cut", ex < 1.0, x < -0x1p-54, x);
    check_f64("exp<1",    opt_exp_lt_one(x),    ex < 1.0, x);
    check_f64("log<-1",   opt_log_lt_neg1(x),   lx < -1.0, x);
    check_f64("log>-1",   opt_log_gt_neg1(x),   lx > -1.0, x);
    check_f64("exp2<=8",  opt_exp2_le_eight(x), e2 <= 8.0, x);
    check_f64("log2>=3",  opt_log2_ge_three(x), l2 >= 3.0, x);
}

int main(void) {
    check_rounding();
    /* Mandatory IEEE-754 edge encodings */
    uint32_t sp32[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u,
        0x007fffffu, 0x00800000u, 0x3f800000u, 0xbf800000u,
        0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u,
        0x7fc00001u, 0x7f800003u, 0xffc00005u
    };
    for (size_t i = 0; i < sizeof(sp32) / sizeof(sp32[0]); i++)
        test_f32_point(u32_f32(sp32[i]));

    /* Offsets in encoding space, wrapping modulo 2^32. */
    float centers32[] = {
        -0.69314718f, -103.972077f, 88.722839f, 1.5849625f, 3.0f,
        0.36787944f, 1.0f, 8.0f, 0.0f, -0.0f
    };
    for (size_t k = 0; k < sizeof(centers32) / sizeof(centers32[0]); k++) {
        uint32_t base = f32_u32(centers32[k]);
        for (int d = -5000; d <= 5000; d++) {
            uint32_t u = base + (uint32_t)d;
            test_f32_point(u32_f32(u));
        }
    }

    /* One binary32 encoding in 2048. */
    for (uint64_t u = 0; u < (1ULL << 32); u += 2048u)
        test_f32_point(u32_f32((uint32_t)u));

    /* Include the real decision boundary for RN64(exp(x)) < 1. */
    uint64_t sp64[] = {
        0xbc8fffffffffffffULL, 0xbc90000000000000ULL, 0xbc90000000000001ULL,
        0x0000000000000000ULL, 0x8000000000000000ULL,
        0x0000000000000001ULL, 0x8000000000000001ULL,
        0x3ff0000000000000ULL, 0xbff0000000000000ULL,
        0x7fefffffffffffffULL, 0xffefffffffffffffULL,
        0x7ff0000000000000ULL, 0xfff0000000000000ULL,
        0x7ff8000000000001ULL, 0x7ff0000000000007ULL
    };
    for (size_t i = 0; i < sizeof(sp64) / sizeof(sp64[0]); i++)
        test_f64_point(u64_f64(sp64[i]));

    double centers64[] = {
        -0.6931471805599453, 0.0, 0.36787944117144233, 1.0, 3.0, 8.0
    };
    for (size_t k = 0; k < sizeof(centers64) / sizeof(centers64[0]); k++) {
        uint64_t base = f64_u64(centers64[k]);
        for (int64_t d = -2000; d <= 2000; d++) {
            test_f64_point(u64_f64(base + (uint64_t)d));
        }
    }

    printf("explog-native: %llu comparisons matched the sampled reference\n",
           (unsigned long long)checked);
    return 0;
}
#endif
