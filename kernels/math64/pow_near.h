/* The exact slow path of pow: x^y between two neighbors of binary64. It is powf_near.h with longer
 * numbers. */
#ifndef ASIF_MATH64_POW_NEAR_H
#define ASIF_MATH64_POW_NEAR_H

#include "powf_near.h"

/* The finite number with the code u, without a sign. m < 2^53. */
static inline asif_m64_binary asif_m64_split64(uint64_t u) {
    uint64_t b = u >> 52;
    uint64_t f = u & 0x000fffffffffffff;
    if (b == 0) return (asif_m64_binary){f, -1074};
    return (asif_m64_binary){f | 0x0010000000000000, (int)b - 1075};
}

/* Whether x^y = z, for x, y, z > 0 of binary64 and its midpoints with an odd z.m. A minus sign of y
 * is in `minus`.
 *
 * With x = a * 2^b for an odd a and y = n / 2^r, where r = 0 or n is odd, the equation says
 * b * n = z.e * 2^r and a^n = z.m^(2^r). For a > 1 it needs 0 < n <= 34 and r <= 5, because z.m has
 * at most 54 bits. For a = 1 the only midpoint is 2^-1075, so n divides 1075 and 2^r divides b. */
static inline uint32_t asif_m64_pow_tie(asif_m64_binary x, uint32_t minus, asif_m64_binary y,
                                        asif_m64_binary z) {
    int tx = __builtin_ctzll(x.m);
    int ty = __builtin_ctzll(y.m);
    uint64_t a = x.m >> tx;
    uint64_t odd = y.m >> ty;
    int b = x.e + tx;
    int ey = y.e + ty;
    if (ey > 10 || ey < -10) return 0;
    uint64_t n = ey > 0 ? odd << ey : odd;
    int r = ey > 0 ? 0 : -ey;
    if (n > 1075) return 0;
    int64_t left = (int64_t)b * (int64_t)n;
    int64_t right = (int64_t)z.e * ((int64_t)1 << r);
    if ((minus != 0 ? -left : left) != right) return 0;
    if (a == 1) return z.m == 1;
    if (minus != 0 || n > 34 || r > 5) return 0;
    /* a^34 and z.m^32 have less than 2048 bits. */
    uint64_t *u = asif_m64_limbs(32);
    uint64_t *w = asif_m64_limbs(32);
    u[0] = 1;
    w[0] = 1;
    for (asif_m64_size i = 0; i < (asif_m64_size)n; i++) asif_m64_mul_limb(u, 32, a);
    for (asif_m64_size i = 0; i < (asif_m64_size)(1ull << r); i++) asif_m64_mul_limb(w, 32, z.m);
    uint64_t rest = 0;
    for (asif_m64_size i = 0; i < 32; i++) rest |= u[i] ^ w[i];
    asif_m64_free(u);
    asif_m64_free(w);
    return rest == 0;
}

/* The code nearest to x^y, which is c or c + 1. x has the code ux, positive and finite, and y the
 * word uy, with 0 < |y| < 2^64. */
static inline uint64_t asif_m64_pow_near(uint64_t c, uint64_t ux, uint64_t uy) {
    asif_m64_binary x = asif_m64_split64(ux);
    asif_m64_binary y = asif_m64_split64(uy & 0x7fffffffffffffff);
    asif_m64_binary p = asif_m64_split64(c);
    asif_m64_binary z = (asif_m64_binary){2 * p.m + 1, p.e - 1};
    uint32_t minus = (uint32_t)(uy >> 63);
    if (asif_m64_pow_tie(x, minus, y, z) != 0) return c + (c & 1);
    asif_m64_binary xl = asif_m64_lead(x);
    asif_m64_binary zl = asif_m64_lead(z);
    uint64_t m = y.e > 0 ? y.m << y.e : y.m;
    uint32_t s = y.e > 0 ? 0 : (uint32_t)(-y.e);
    uint32_t above = asif_m64_ln_side(minus, m, s, xl.m, xl.e, zl.m, zl.e);
    return c + above;
}

#endif
