/* The cube root, correctly rounded.
 *
 * |x| = m * 2^(104 + 3k) for an integer m of 53 to 55 bits. The significand of the result is the
 * integer y next to the cube root of m * 2^104. A few binary64 operations guess it, and a
 * comparison of integers checks the guess. A wrong guess is rare, and a search bit by bit then
 * finds y. So no rounding error of the guess matters for the result. */
#ifndef ASIF_MATH64_CBRT_H
#define ASIF_MATH64_CBRT_H

#include "wide.h"

/* 2^(-r/3). */
static const double ASIF_M64_CBRT_SCALE[3] = {1.0, 0x1.965fea53d6e3dp-1, 0x1.428a2f98d728bp-1};

/* The significand of the cube root of m * 2^r / 2^52, for 2^52 <= m < 2^53 and r < 3. Nothing is
 * proved about it. */
static inline uint64_t asif_m64_cbrt_guess(uint64_t m, uint64_t r) {
    double t = asif_m64_u2d(m + 0x3fe0000000000000);
    double a = asif_m64_u2d(m + 0x3fe0000000000000 + (r << 52));
    /* A polynomial for 1/cbrt(t) with an error of 2^-12, then one step of third order. */
    double t2 = t * t;
    double p = fma(fma(t, -0x1.99154744057f5p-5, 0x1.456220696234cp-2), t2,
                   fma(t, -0x1.9eb31f3076e9ap-1, 0x1.8ab91ba763fe7p+0));
    double d = fma(-(t * p), p * p, 1.0);
    double v = fma(p * d, fma(d, 0x1.c71c71c71c71cp-3, 0x1.5555555555555p-2), p);
    /* z is the cube root of a to 32 bits, and a - z*z*z is computed almost without error. */
    double y = v * ASIF_M64_CBRT_SCALE[r];
    double s = y * y;
    double z = a * s;
    double h = z * z;
    double e = fma(-fma(z, z, -h), z, fma(-h, z, a));
    return asif_m64_d2u(fma(e, s * 0x1.5555555555555p-2, z)) - 0x3fe0000000000000;
}

/* Whether y - 1/2 is below the cube root of m * 2^104, for 0 < y <= 2^54. They are never equal,
 * because (2y-1)^3 is odd. */
static inline int asif_m64_cbrt_above(uint64_t m, uint64_t y) {
    uint64_t t = 2 * y - 1;
    return asif_m64_mul_high((unsigned __int128)t * t, t) < (unsigned __int128)m << 43;
}

/* The greatest such y. */
static inline uint64_t asif_m64_cbrt_search(uint64_t m) {
    uint64_t y = 0, b = 0x0020000000000000;
    for (asif_m64_size i = 0; i < 54; i++) {
        if (asif_m64_cbrt_above(m, y + b)) y = y + b;
        b = b >> 1;
    }
    return y;
}

static inline double as_if_cbrt_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    /* Zeros, infinities and NaNs. */
    if (u - 1 >= 0x7fefffffffffffff) return x + x;
    asif_m64_scaled n = asif_m64_normalize(u);
    uint64_t q = n.e / 3, r = n.e % 3;
    uint64_t m = n.m << r;
    uint64_t y = asif_m64_cbrt_guess(n.m, r);
    if (!(y < 0x0040000000000000 && asif_m64_cbrt_above(m, y) && !asif_m64_cbrt_above(m, y + 1)))
        y = asif_m64_cbrt_search(m);
    return asif_m64_u2d((w & 0x8000000000000000) + ((q + 664) << 52) + y);
}

#endif
