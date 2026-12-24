/* x*y + z rounded once to binary64, with integers and without a fused operation.
 *
 * The product of two significands has 106 bits. It and the one of z go to the top of 126 bits, and
 * the smaller exponent moves to the larger one. The bits that this drops are gathered in the lowest
 * bit that is left. It lies far below the rounding position, so it does not change on which side
 * of a midpoint the sum is. */
#ifndef ASIF_MATH64_FMA_H
#define ASIF_MATH64_FMA_H

#include "wide.h"

/* m * 2^(e - 2324) with the sign bit s. */
typedef struct asif_m64_term {
    unsigned __int128 m;
    uint64_t e, s;
} asif_m64_term;

/* m / 2^s for 0 < m < 2^127. If it is not an integer, the odd one of its two neighbors. */
static inline unsigned __int128 asif_m64_shift_odd(unsigned __int128 m, uint64_t s) {
    if (s > 126) return 1;
    unsigned __int128 q = m >> s;
    return (q << s) == m ? q : q | 1;
}

/* a + b for a.e >= b.e and 2^124 <= m < 2^126 in both, as a multiple of 2^a.e. If it is not one,
 * the odd one of its two neighbors. a.m is even. */
static inline asif_m64_term asif_m64_add_odd(asif_m64_term a, asif_m64_term b) {
    unsigned __int128 m = asif_m64_shift_odd(b.m, a.e - b.e);
    if (a.s == b.s) return (asif_m64_term){a.m + m, a.e, a.s};
    if (m <= a.m) return (asif_m64_term){a.m - m, a.e, a.s};
    return (asif_m64_term){m - a.m, a.e, b.s};
}

/* The number of zero bits in front of m, for m > 0. */
static inline uint64_t asif_m64_zeros(unsigned __int128 m) {
    uint64_t h = (uint64_t)(m >> 64);
    if (h != 0) return (uint64_t)__builtin_clzll(h);
    return (uint64_t)__builtin_clzll((uint64_t)m) + 64;
}

/* The code nearest to m * 2^(e - 2324), ties to even, for 2^126 <= m < 2^127. A code is the
 * encoding of a number without its sign, and that of infinity is the largest one. */
static inline uint64_t asif_m64_round_even(unsigned __int128 m, uint64_t e) {
    /* A normal result is q * 2^b units of 2^-1074, where q is m without its low 74 bits. */
    uint64_t b = 0, s = 74;
    if (e < 1176) s = 1250 - e;
    else b = e - 1176;
    if (s > 127) return 0;
    uint64_t q = (uint64_t)(m >> s);
    unsigned __int128 r = m - ((unsigned __int128)q << s);
    unsigned __int128 half = (unsigned __int128)1 << (s - 1);
    uint64_t c = (b << 52) + q;
    if (half < r || (r == half && (q & 1) != 0)) c = c + 1;
    return c < 0x7ff0000000000000 ? c : 0x7ff0000000000000;
}

static inline double as_if_fma_cr(double x, double y, double z) {
    uint64_t a = asif_m64_d2u(x), b = asif_m64_d2u(y), c = asif_m64_d2u(z);
    uint64_t i = a & 0x7fffffffffffffff, j = b & 0x7fffffffffffffff, l = c & 0x7fffffffffffffff;
    /* If a factor is zero, infinite or a NaN, then the product is exact. */
    if (i - 1 >= 0x7fefffffffffffff || j - 1 >= 0x7fefffffffffffff) return x * y + z;
    /* z is infinite or a NaN. The product could overflow here, and x does not. */
    if (l >= 0x7ff0000000000000) return x + z;
    if (l == 0) return x * y;
    asif_m64_scaled u = asif_m64_normalize(i), v = asif_m64_normalize(j), w = asif_m64_normalize(l);
    asif_m64_term p = {((unsigned __int128)u.m * v.m) << 20, u.e + v.e + 52,
                       (a ^ b) & 0x8000000000000000};
    asif_m64_term q = {(unsigned __int128)w.m << 72, w.e + 1126, c & 0x8000000000000000};
    asif_m64_term r = p.e < q.e ? asif_m64_add_odd(q, p) : asif_m64_add_odd(p, q);
    if (r.m == 0) return 0.0;
    uint64_t n = asif_m64_zeros(r.m) - 1;
    return asif_m64_u2d(r.s + asif_m64_round_even(r.m << n, r.e - n));
}

#endif
