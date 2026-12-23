/* 1/sqrt(x), correctly rounded.
 *
 * x = m * 2^(2k) for an integer m with 2^52 <= m < 2^54. The significand of the result is the
 * integer y next to 2^79/sqrt(m). Binary64 operations guess it, and a comparison of integers checks
 * the guess. A wrong guess is rare, and a search bit by bit then finds y. So no rounding error of
 * the guess matters for the result. */
#ifndef ASIF_MATH64_RSQRT_H
#define ASIF_MATH64_RSQRT_H

#include "wide.h"

/* The significand of 2^79/sqrt(m * 2^r), for 2^52 <= m < 2^53 and r < 2. Nothing is proved about
 * it. */
static inline uint64_t asif_m64_rsqrt_guess(uint64_t m, uint64_t r) {
    double a = asif_m64_u2d(m + 0x3fe0000000000000 + (r << 52));
    double y = 1.0 / sqrt(a);
    /* 1 - a*y*y is computed almost without error. */
    double h = y * y;
    double e = fma(-a, fma(y, y, -h), fma(-a, h, 1.0));
    return asif_m64_d2u(fma(0.5 * y, e, y)) - 0x3fd0000000000000;
}

/* Whether y - 1/2 is below 2^79/sqrt(m), for 1 < y <= 2^54 and 0 < m. They are never equal, because
 * no power of two has an odd divisor above 1. */
static inline int asif_m64_rsqrt_above(uint64_t m, uint64_t y) {
    uint64_t t = 2 * y - 1;
    return asif_m64_mul_high((unsigned __int128)t * t, m) >> 96 == 0;
}

/* The greatest such y. */
static inline uint64_t asif_m64_rsqrt_search(uint64_t m) {
    uint64_t y = 0, b = 0x0020000000000000;
    for (asif_m64_size i = 0; i < 54; i++) {
        if (asif_m64_rsqrt_above(m, y + b)) y = y + b;
        b = b >> 1;
    }
    return y;
}

/* Zeros give infinities of the same sign, +inf gives +0, and negative numbers give a NaN. */
static inline double as_if_rsqrt_cr(double x) {
    uint64_t u = asif_m64_d2u(x);
    if (u - 1 >= 0x7fefffffffffffff) return 1.0 / sqrt(x);
    asif_m64_scaled n = asif_m64_normalize(u);
    uint64_t r = n.e % 2;
    uint64_t m = n.m << r;
    uint64_t y = asif_m64_rsqrt_guess(n.m, r);
    if (!(y < 0x0040000000000000 && asif_m64_rsqrt_above(m, y) && !asif_m64_rsqrt_above(m, y + 1)))
        y = asif_m64_rsqrt_search(m);
    return asif_m64_u2d(((1558 - n.e / 2) << 52) + y);
}

#endif
