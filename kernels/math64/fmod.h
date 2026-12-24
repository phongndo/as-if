/* The remainder x - n*y with n = trunc(x/y), which is a number of the format, so nothing rounds.
 *
 * With x = m * 2^i and y = n * 2^j for integers m and n below 2^53 and i >= j, the remainder is
 * (m * 2^(i-j) mod n) * 2^j. A step of the reduction takes 64 of the i-j <= 2045 bits. One division
 * of 64-bit integers is enough if |x/y| is below 2^11. */
#ifndef ASIF_MATH64_FMOD_H
#define ASIF_MATH64_FMOD_H

#include "base.h"

/* m * 2^s mod n for m < 2^53 and s <= 64. */
static inline uint64_t asif_m64_wide_mod(uint64_t m, uint64_t s, uint64_t n) {
    if (s < 12) return (m << s) % n;
    return (uint64_t)(((unsigned __int128)m << s) % n);
}

/* The code of the number m * 2^j / 2^1074, for 0 < m < 2^53. */
static inline uint64_t asif_m64_exact_code(uint64_t m, uint64_t j) {
    uint64_t z = (uint64_t)__builtin_clzll(m) - 11;
    if (j < z) return m << j;
    return ((j - z) << 52) + (m << z);
}

static inline double as_if_fmod_cr(double x, double y) {
    uint64_t a = asif_m64_d2u(x) & 0x7fffffffffffffff;
    uint64_t b = asif_m64_d2u(y) & 0x7fffffffffffffff;
    /* |x| < |y|, also for an infinite y. */
    if (a < b && b <= 0x7ff0000000000000) return x;
    /* x is infinite, y is zero, or one of them is a NaN: 0/0, inf/inf or a NaN. */
    if (a >= 0x7ff0000000000000 || b > 0x7ff0000000000000 || b == 0) {
        double t = x * y;
        return t / t;
    }
    uint64_t i = a >> 52, j = b >> 52;
    uint64_t m = a & 0xfffffffffffff, n = b & 0xfffffffffffff;
    if (i != 0) {
        m = m + 0x10000000000000;
        i = i - 1;
    }
    if (j != 0) {
        n = n + 0x10000000000000;
        j = j - 1;
    }
    uint64_t d = i - j;
    int whole = (int)(d / 64);
    for (int s = 0; s < whole; s++) m = asif_m64_wide_mod(m, 64, n);
    m = asif_m64_wide_mod(m, d % 64, n);
    uint64_t sign = asif_m64_d2u(x) & 0x8000000000000000;
    if (m == 0) return asif_m64_u2d(sign);
    return asif_m64_u2d(sign + asif_m64_exact_code(m, j));
}

#endif
