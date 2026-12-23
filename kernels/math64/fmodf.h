/* The remainder x - n*y with n = trunc(x/y), which is a number of the format, so nothing rounds.
 *
 * With x = m * 2^i and y = n * 2^j for integers m and n below 2^24 and i >= j, the remainder is
 * (m * 2^(i-j) mod n) * 2^j. A step of the reduction takes 40 of the i-j <= 253 bits, so that one
 * division is enough for most quotients. */
#ifndef ASIF_MATH64_FMODF_H
#define ASIF_MATH64_FMODF_H

#include "base.h"

/* m * 2^s mod n for m < 2^24 and s <= 40. */
static inline uint64_t asif_m64_shift_mod(uint64_t m, uint32_t s, uint64_t n) {
    return (m << s) % n;
}

static inline float as_if_fmodf_cr(float x, float y) {
    uint32_t a = asif_m64_f2u(x) & 0x7fffffff;
    uint32_t b = asif_m64_f2u(y) & 0x7fffffff;
    /* |x| < |y|, also for an infinite y. */
    if (a < b && b <= 0x7f800000) return x;
    /* x is infinite, y is zero, or one of them is a NaN: 0/0, inf/inf or a NaN. */
    if (a >= 0x7f800000 || b > 0x7f800000 || b == 0) {
        float t = x * y;
        return t / t;
    }
    uint32_t i = a >> 23, j = b >> 23;
    uint64_t m = a & 0x7fffff, n = b & 0x7fffff;
    if (i != 0) {
        m = m + 0x800000;
        i = i - 1;
    }
    if (j != 0) {
        n = n + 0x800000;
        j = j - 1;
    }
    uint32_t k = i - j;
    int whole = (int)(k / 40);
    for (int s = 0; s < whole; s++) m = asif_m64_shift_mod(m, 40, n);
    m = asif_m64_shift_mod(m, k % 40, n);
    /* One unit of m is 2^(j-149). Both conversions and the product are exact. */
    double r = (double)m * asif_m64_u2d((uint64_t)(j + 874) << 52);
    return asif_m64_u2f(asif_m64_f2u((float)r) | (asif_m64_f2u(x) & 0x80000000));
}

#endif
