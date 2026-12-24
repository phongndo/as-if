/* e^x - 1 as a sum of two doubles with a relative error, for expm1, sinh, cosh and tanh. */
#ifndef ASIF_MATH64_EXPM1_CORE_H
#define ASIF_MATH64_EXPM1_CORE_H

#include "dd.h"
#include "exp_core.h"

/* The number 2^k * (p.hi + p.lo). */
typedef struct asif_m64_scaled_dd {
    asif_m64_dd p;
    int k;
} asif_m64_scaled_dd;

/* e^x for |x| <= 746, with an error below 17/2^74 * 2^(j/128), where j < 128. Here p.hi is between
 * 0.99 and 2.01, and |p.lo| < 2^-17. The steps are those of exp. */
static inline asif_m64_scaled_dd asif_m64_exp_parts(double x) {
    double k = rint(x * 0x1.71547652b82fep+7);
    int n = (int)k;
    asif_m64_dd r = asif_m64_fast_two_sum(x - k * 0x1.62e42fefap-8, k * -0x1.cf79abc9e3b3ap-47);
    return (asif_m64_scaled_dd){asif_m64_exp_core(r.hi, r.lo, (uint32_t)n & 127), n >> 7};
}

/* e^x for |x| <= 700 as one sum, with a relative error below 2^-69 and |lo| <= 2^-53 hi. */
static inline asif_m64_dd asif_m64_exp_dd(double x) {
    asif_m64_scaled_dd y = asif_m64_exp_parts(x);
    double t = asif_m64_u2d((uint64_t)(int64_t)(y.k + 1023) << 52);
    return asif_m64_fast_two_sum(y.p.hi * t, y.p.lo * t);
}

/* (e^x - 1)/x for |x| <= 1/16 with an error below 2^-67, and |lo| < 2^-15.
 *
 * This is 1 + x/2 + x^2/6 + x^3 * (1/4! + x/5! + ... + x^7/11!). The first two terms are exact, and
 * the third one is a product of two double-doubles. */
static inline asif_m64_dd asif_m64_expm1_ratio(double x) {
    asif_m64_dd s = asif_m64_two_prod(x, x);
    double a = fma(x, 0x1.1111111111111p-7, 0x1.5555555555555p-5);
    double b = fma(x, 0x1.a01a01a01a01ap-13, 0x1.6c16c16c16c17p-10);
    double c = fma(x, 0x1.71de3a556c734p-19, 0x1.a01a01a01a01ap-16);
    double d = fma(x, 0x1.ae64567f544e4p-26, 0x1.27e4fb7789f5cp-22);
    double q = fma(s.hi * s.hi, fma(s.hi, d, c), fma(s.hi, b, a));
    asif_m64_dd p = asif_m64_two_prod(s.hi, 0x1.5555555555555p-3);
    double l = fma(s.hi, 0x1.5555555555555p-57, fma(s.lo, 0x1.5555555555555p-3, p.lo));
    asif_m64_dd u = asif_m64_fast_two_sum(1.0, x * 0.5);
    asif_m64_dd v = asif_m64_fast_two_sum(u.hi, p.hi);
    return (asif_m64_dd){v.hi, fma(x * s.hi, q, v.lo + (u.lo + l))};
}

/* e^x - 1 for 2^-54 <= |x| <= 64, with a relative error below 9/10 * 2^-65 and |lo| <= 2^-53 |hi|.
 *
 * From 1/16 on, 1 is less than 17 times as large as the result, so the difference of e^x and 1 is
 * accurate enough. */
static inline asif_m64_dd asif_m64_expm1_core(double x) {
    if (fabs(x) < 0x1p-4) return asif_m64_dd_norm(asif_m64_dd_mul_d(asif_m64_expm1_ratio(x), x));
    asif_m64_scaled_dd y = asif_m64_exp_parts(x);
    double t = asif_m64_u2d((uint64_t)(int64_t)(y.k + 1023) << 52);
    asif_m64_dd s = asif_m64_two_sum(y.p.hi * t, -1.0);
    return asif_m64_fast_two_sum(s.hi, fma(y.p.lo, t, s.lo));
}

#endif
