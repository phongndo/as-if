/* sqrt(x*x + y*y), correctly rounded.
 *
 * With |x| = m * 2^i and |y| = n * 2^j for integers m and n below 2^53, |y| <= |x| and d = i - j,
 * the result is sqrt(m*m + n*n/4^d) * 2^i. If d > 26, that rounds to |x|. Else the integer part p
 * of 4*(m*m + n*n/4^d) and the bits below it decide. Binary64 operations guess the significand of
 * the result, and a comparison of squares checks the guess. After a wrong one, which is rare, a
 * search bit by bit finds the right one. So no rounding error of the guess matters for the result. */
#ifndef ASIF_MATH64_HYPOT_H
#define ASIF_MATH64_HYPOT_H

#include "base.h"

/* The integer nearest to sqrt(m*m + n*n/4^d) / 2^g, except in rare cases. Below 2^52, where the
 * result is subnormal, the root rounds twice and more of the guesses are wrong. Nothing is proved
 * about it. */
static inline uint64_t asif_m64_hypot_guess(uint64_t m, uint64_t n, uint64_t d, uint64_t g) {
    double a = (double)m;
    double b = (double)n * asif_m64_u2d((1023 - d) << 52);
    /* The squares and their sum, almost without error, and one step of Newton for the root. */
    double h = a * a;
    double l = b * b;
    double s = h + l;
    double e = ((h - s) + l) + (fma(a, a, -h) + fma(b, b, -l));
    double r = sqrt(s);
    r = r + (fma(-r, r, s) + e) * (0.5 / r);
    if (r < 0x1p52) return asif_m64_d2u(r + 0x1p52) - 0x4330000000000000;
    return asif_m64_d2u(r) - ((1074 + g) << 52);
}

/* The square of twice the root is p, or a number between p and p+1 if `rest` is not 0. The result
 * has the significand root / 2^g. */
typedef struct asif_m64_radicand {
    unsigned __int128 p;
    uint64_t rest, g;
} asif_m64_radicand;

/* 4*(m*m + n*n/4^d), for m and n below 2^53 and d <= 26. The root has 54 bits if p has 109. */
static inline asif_m64_radicand asif_m64_hypot_sum(uint64_t m, uint64_t n, uint64_t d) {
    unsigned __int128 low = (unsigned __int128)(2 * n) * (2 * n);
    unsigned __int128 p = (unsigned __int128)(2 * m) * (2 * m) + (low >> (2 * d));
    uint64_t rest = (uint64_t)low & (((uint64_t)1 << (2 * d)) - 1);
    return (asif_m64_radicand){p, rest, (uint64_t)(p >> 108)};
}

/* Whether (y - 1/2) * 2^g is below the root, for 0 < y <= 2^54, or equal to it for an even y. */
static inline int asif_m64_hypot_above(asif_m64_radicand t, uint64_t y) {
    uint64_t r = (2 * y - 1) << t.g;
    unsigned __int128 s = (unsigned __int128)r * r;
    return s < t.p || (s == t.p && (t.rest != 0 || (y & 1) == 0));
}

/* The greatest such y. */
static inline uint64_t asif_m64_hypot_search(asif_m64_radicand t) {
    uint64_t y = 0, b = 0x0020000000000000;
    for (asif_m64_size i = 0; i < 54; i++) {
        if (asif_m64_hypot_above(t, y + b)) y = y + b;
        b = b >> 1;
    }
    return y;
}

static inline double as_if_hypot_cr(double x, double y) {
    uint64_t u = asif_m64_d2u(x) & 0x7fffffffffffffff;
    uint64_t v = asif_m64_d2u(y) & 0x7fffffffffffffff;
    uint64_t a = u < v ? v : u, b = u < v ? u : v;
    if (a >= 0x7ff0000000000000) {
        /* An infinity counts, even if the other argument is a NaN. */
        if (a == 0x7ff0000000000000 || b == 0x7ff0000000000000)
            return asif_m64_u2d(0x7ff0000000000000);
        return x + y;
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
    if (d > 26 || b == 0) return asif_m64_u2d(a);
    asif_m64_radicand t = asif_m64_hypot_sum(m, n, d);
    uint64_t r = asif_m64_hypot_guess(m, n, d, t.g);
    if (!(r < 0x0040000000000000 && asif_m64_hypot_above(t, r) && !asif_m64_hypot_above(t, r + 1)))
        r = asif_m64_hypot_search(t);
    uint64_t c = ((i + t.g) << 52) + r;
    return asif_m64_u2d(c < 0x7ff0000000000000 ? c : 0x7ff0000000000000);
}

#endif
