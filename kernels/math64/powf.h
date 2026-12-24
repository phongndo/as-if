/* x^y rounded once to binary32.
 *
 * ln|x| comes from the core of the logarithms, and t = y * ln|x| = k*ln(2)/128 + r goes through the
 * core of the exponentials. The error of the result in binary64 is less than 2^-42 of it. If both
 * ends of that interval round to the same number, that number is the answer. Otherwise they are
 * neighbors, and asif_m64_powf_near decides. */
#ifndef ASIF_MATH64_POWF_H
#define ASIF_MATH64_POWF_H

#include "exp_core.h"
#include "log_core.h"
#include "powf_near.h"

/* For the code u of |y| > 0: 0 if y is no integer, 1 if it is odd, 2 if it is even or infinite. */
static inline uint32_t asif_m64_parity32(uint32_t u) {
    uint32_t e = u >> 23;
    if (e < 127) return 0;
    if (e > 150) return 2;
    uint32_t m = (u & 0x7fffff) | 0x800000;
    uint32_t s = 150 - e;
    if ((m & ((1u << s) - 1)) != 0) return 0;
    return 2 - (m >> s & 1);
}

/* The positive finite number with the code u as the code of a binary64 number. Integers do this,
 * because a conversion gives 0 for a small number if the processor flushes subnormal numbers. */
static inline uint64_t asif_m64_widen32(uint32_t u) {
    uint64_t v = (uint64_t)u;
    if (v >= 0x800000) return (v << 29) + 0x3800000000000000;
    uint64_t z = (uint64_t)__builtin_clzll(v);
    return ((936 - z) << 52) + (v << (z - 11));
}

/* e^t for |t| <= 104 with a relative error below 2^-44. */
static inline double asif_m64_exp_near(double t) {
    /* 128/ln(2) and ln(2)/128 */
    double k = rint(t * 0x1.71547652b82fep+7);
    double r = fma(k, -0x1.62e42fefa39efp-8, t);
    int n = (int)k;
    asif_m64_dd p = asif_m64_exp_core(r, 0.0, (uint32_t)n & 127);
    return (p.hi + p.lo) * asif_m64_u2d((uint64_t)(int64_t)((n >> 7) + 1023) << 52);
}

static inline float as_if_powf_cr(float x, float y) {
    uint32_t ux = asif_m64_f2u(x);
    uint32_t uy = asif_m64_f2u(y);
    uint32_t ax = ux & 0x7fffffff;
    uint32_t ay = uy & 0x7fffffff;
    /* x^0 and 1^y, also for a NaN. */
    if (ay == 0 || ux == 0x3f800000) return 1.0f;
    if (ax > 0x7f800000 || ay > 0x7f800000) return x + y;
    uint32_t p = asif_m64_parity32(ay);
    uint32_t sign = p == 1 ? ux & 0x80000000 : 0;
    /* (-1)^y for an integer or infinite y. */
    if (ax == 0x3f800000 && p != 0) return asif_m64_u2f(sign | 0x3f800000);
    /* 0, an infinity, or an infinite y: the result is 0 or an infinity. */
    if (ax == 0 || ax == 0x7f800000 || ay == 0x7f800000) {
        uint32_t up = (ax > 0x3f800000 ? 1 : 0) ^ (uy >> 31);
        return asif_m64_u2f(sign | (up != 0 ? 0x7f800000 : 0));
    }
    /* x < 0 and y is not an integer. */
    if (ux != ax && p == 0) return (x - x) / (x - x);
    asif_m64_dd l = asif_m64_ln(asif_m64_normalize(asif_m64_widen32(ax)));
    double t = (double)y * l.hi;
    if (t > 89.0) return asif_m64_u2f(sign | 0x7f800000);
    if (t < -104.0) return asif_m64_u2f(sign);
    double d = asif_m64_exp_near(t);
    uint32_t c = asif_m64_f2u((float)(d * 0x1.ffffffffff8p-1));
    uint32_t h = asif_m64_f2u((float)(d * 0x1.00000000004p+0));
    if (c == h) return asif_m64_u2f(sign | c);
    uint32_t w = asif_m64_powf_near(c, ax, uy);
    return asif_m64_u2f(sign | w);
}

#endif
