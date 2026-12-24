/* The exact slow path of powf: x^y between two neighbors of binary32.
 *
 * When the fast path cannot decide, the result has the code c or c + 1, and only the midpoint z
 * between them matters. First comes the test for x^y = z, with integers. It is needed because the
 * comparison of the logarithms does not end for equal numbers. Then asif_m64_ln_side decides. */
#ifndef ASIF_MATH64_POWF_NEAR_H
#define ASIF_MATH64_POWF_NEAR_H

#include "ln_side.h"

/* The number m * 2^e. */
typedef struct asif_m64_binary {
    uint64_t m;
    int e;
} asif_m64_binary;

/* The finite number with the code u, without a sign. m < 2^24. */
static inline asif_m64_binary asif_m64_split32(uint32_t u) {
    uint32_t b = u >> 23;
    uint32_t f = u & 0x7fffff;
    if (b == 0) return (asif_m64_binary){f, -149};
    return (asif_m64_binary){f | 0x800000, (int)b - 150};
}

/* The same number as m/2^57 * 2^e with 2^57 <= m < 2^58, for 0 < m < 2^58. */
static inline asif_m64_binary asif_m64_lead(asif_m64_binary v) {
    int z = __builtin_clzll(v.m);
    return (asif_m64_binary){v.m << (z - 6), v.e + 63 - z};
}

/* Whether x^y = z, for x, y, z > 0 of binary32 and its midpoints with an odd z.m. A minus sign of y
 * is in `minus`.
 *
 * With x = a * 2^b for an odd a and y = n / 2^r, where r = 0 or n is odd, the equation says
 * b * n = z.e * 2^r and a^n = z.m^(2^r). For a > 1 it needs 0 < n <= 16 and r <= 3, because z.m has
 * at most 25 bits. */
static inline uint32_t asif_m64_powf_tie(asif_m64_binary x, uint32_t minus, asif_m64_binary y,
                                         asif_m64_binary z) {
    int tx = __builtin_ctzll(x.m);
    int ty = __builtin_ctzll(y.m);
    uint64_t a = x.m >> tx;
    uint64_t odd = y.m >> ty;
    int b = x.e + tx;
    int ey = y.e + ty;
    if (ey > 8 || ey < -7) return 0;
    uint64_t n = ey > 0 ? odd << ey : odd;
    int r = ey > 0 ? 0 : -ey;
    int64_t left = (int64_t)b * (int64_t)n;
    int64_t right = (int64_t)z.e * ((int64_t)1 << r);
    if ((minus != 0 ? -left : left) != right) return 0;
    if (a == 1) return z.m == 1;
    if (minus != 0 || n > 16 || r > 3) return 0;
    uint64_t *u = asif_m64_limbs(8);
    uint64_t *w = asif_m64_limbs(8);
    u[0] = 1;
    w[0] = 1;
    for (asif_m64_size i = 0; i < (asif_m64_size)n; i++) asif_m64_mul_limb(u, 8, a);
    for (asif_m64_size i = 0; i < (asif_m64_size)(1ull << r); i++) asif_m64_mul_limb(w, 8, z.m);
    uint64_t rest = 0;
    for (asif_m64_size i = 0; i < 8; i++) rest |= u[i] ^ w[i];
    asif_m64_free(u);
    asif_m64_free(w);
    return rest == 0;
}

/* The code nearest to x^y, which is c or c + 1. x has the code ux, positive and finite, and y the
 * word uy, with 0 < |y| < 2^64. No larger y has a guess that is not sure. */
static inline uint32_t asif_m64_powf_near(uint32_t c, uint32_t ux, uint32_t uy) {
    asif_m64_binary x = asif_m64_split32(ux);
    asif_m64_binary y = asif_m64_split32(uy & 0x7fffffff);
    if (y.e > 40) return c;
    asif_m64_binary p = asif_m64_split32(c);
    asif_m64_binary z = (asif_m64_binary){2 * p.m + 1, p.e - 1};
    uint32_t minus = uy >> 31;
    if (asif_m64_powf_tie(x, minus, y, z) != 0) return c + (c & 1);
    asif_m64_binary xl = asif_m64_lead(x);
    asif_m64_binary zl = asif_m64_lead(z);
    uint64_t m = y.e > 0 ? y.m << y.e : y.m;
    uint32_t s = y.e > 0 ? 0 : (uint32_t)(-y.e);
    uint32_t above = asif_m64_ln_side(minus, m, s, xl.m, xl.e, zl.m, zl.e);
    return c + above;
}

#endif
