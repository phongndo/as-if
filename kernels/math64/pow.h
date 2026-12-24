/* x^y rounded once to binary64.
 *
 * The fast path computes y * ln|x| and its exponential in double-double. Its error is less than
 * 2^-66 of the result, so it fails to find the rounded result about once in 5700 calls. Then
 * asif_m64_pow_near decides between the two neighbors. The special values are those of Annex F of
 * the C standard. */
#ifndef ASIF_MATH64_POW_H
#define ASIF_MATH64_POW_H

#include "pow_core.h"
#include "pow_near.h"

/* For the code u of |y| > 0: 0 if y is no integer, 1 if it is odd, 2 if it is even or infinite. */
static inline uint32_t asif_m64_parity64(uint64_t u) {
    uint32_t e = (uint32_t)(u >> 52);
    if (e < 1023) return 0;
    if (e > 1075) return 2;
    uint64_t m = (u & 0x000fffffffffffff) | 0x0010000000000000;
    uint32_t s = 1075 - e;
    if ((m & ((1ull << s) - 1)) != 0) return 0;
    return 2 - (uint32_t)(m >> s & 1);
}

static inline double as_if_pow_cr(double x, double y) {
    uint64_t ux = asif_m64_d2u(x);
    uint64_t uy = asif_m64_d2u(y);
    uint64_t ax = ux & 0x7fffffffffffffff;
    uint64_t ay = uy & 0x7fffffffffffffff;
    /* x^0 and 1^y, also for a NaN. */
    if (ay == 0 || ux == 0x3ff0000000000000) return 1.0;
    if (ax > 0x7ff0000000000000 || ay > 0x7ff0000000000000) return x + y;
    uint32_t p = asif_m64_parity64(ay);
    uint64_t sign = p == 1 ? ux & 0x8000000000000000 : 0;
    /* (-1)^y for an integer or infinite y. */
    if (ax == 0x3ff0000000000000 && p != 0) return asif_m64_u2d(sign | 0x3ff0000000000000);
    /* x is 0 or an infinity, or |y| >= 2^64: the result is or rounds to 0 or an infinity. */
    if (ax == 0 || ax == 0x7ff0000000000000 || ay >= 0x43f0000000000000) {
        uint64_t up = (ax > 0x3ff0000000000000 ? 1 : 0) ^ (uy >> 63);
        return asif_m64_u2d(sign | (up != 0 ? 0x7ff0000000000000 : 0));
    }
    /* x < 0 and y is not an integer. */
    if (ux != ax && p == 0) return (x - x) / (x - x);
    /* |y| < 2^-64, so |y * ln(x)| < 2^-54. */
    if (ay < 0x3bf0000000000000) return 1.0;
    asif_m64_dd t = asif_m64_dd_mul_d(asif_m64_pow_ln(asif_m64_normalize(ax)), y);
    if (t.hi > 709.8) return asif_m64_u2d(sign | 0x7ff0000000000000);
    if (t.hi < -745.2) return asif_m64_u2d(sign);
    asif_m64_guess g = asif_m64_pow_exp(t);
    if (g.sure != 0) return asif_m64_u2d(sign | g.c);
    uint64_t w = asif_m64_pow_near(g.c, ax, uy);
    return asif_m64_u2d(sign | w);
}

#endif
