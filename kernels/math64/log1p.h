/* ln(1 + x) rounded once to binary64. */
#ifndef ASIF_MATH64_LOG1P_H
#define ASIF_MATH64_LOG1P_H

#include "dd.h"
#include "dd_round.h"
#include "hyper_side.h"
#include "log_dd.h"

/* ln(1 + x)/x for |x| <= 2^-7 with an error below 2^-66, and |lo| <= 2^-15.
 *
 * This is 1 - x/2 + x^2 * (1/3 - x/4 + ... - x^7/10), and the first two terms are exact. */
static inline asif_m64_dd asif_m64_log1p_ratio(double x) {
    double s = x * x;
    asif_m64_dd u = asif_m64_fast_two_sum(1.0, -(x * 0.5));
    return (asif_m64_dd){u.hi, fma(s, asif_m64_ln_tail(x, s), u.lo)};
}

/* ln(1 + x) for x > -1 with |x| >= 2^-54. The error is below 9/10 * 2^-64 of the result, and below
 * 2^-71 from |x| = 2^-7 on. The second word is at most 2^-52 of the first one. */
static inline asif_m64_dd asif_m64_log1p_dd(double x) {
    if (fabs(x) < 0x1p-7) return asif_m64_dd_norm(asif_m64_dd_mul_d(asif_m64_log1p_ratio(x), x));
    /* Here 1 does not count. */
    if (x >= 0x1p800) return asif_m64_ln(asif_m64_normalize(asif_m64_d2u(x)));
    return asif_m64_log_dd(asif_m64_two_sum(1.0, x));
}

/* The code nearest to |ln(1 + x)|, or a neighbor, for the same x. */
static inline asif_m64_guess asif_m64_log1p_guess(double x) {
    asif_m64_dd p = asif_m64_log1p_dd(x);
    asif_m64_dd q = (asif_m64_dd){x < 0.0 ? -p.hi : p.hi, x < 0.0 ? -p.lo : p.lo};
    return asif_m64_dd_near(q, q.hi < 0.25 ? 64 : 69);
}

/* The code nearest to |ln(1 + x)|, which is c or c + 1, for the x with the magnitude u >= 2^-1022
 * and the sign `minus`. For the midpoint y between them, ln(1 + x) > y if and only if
 * x > e^y - 1, and -ln(1 - x) > y if and only if x > 1 - e^-y. */
static inline __attribute__((noinline)) uint64_t asif_m64_log1p_near(uint32_t minus, uint64_t u,
                                                                     uint64_t c) {
    asif_m64_point y = asif_m64_mid(c);
    uint64_t m = ((u & 0xfffffffffffff) | 0x10000000000000) << 11;
    uint32_t above = asif_m64_hyper_above(minus == 0 ? ASIF_M64_EXPM1 : ASIF_M64_REST, y.m,
                                          0 - (uint32_t)y.e, m, (int)(u >> 52) - 1086);
    return above == 0 ? c + 1 : c;
}

static inline double as_if_log1p_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    /* Below 2^-54 the square term is less than half a unit in the last place. */
    if (u < 0x3c90000000000000) return x;
    /* Infinities, NaNs and numbers up to -1. */
    if (u >= 0x7ff0000000000000 || w >= 0xbff0000000000000) {
        if (w == 0x7ff0000000000000) return x;
        if (w == 0xbff0000000000000) return asif_m64_u2d(0xfff0000000000000);
        return asif_m64_u2d(0x7ff8000000000000);
    }
    asif_m64_guess r = asif_m64_log1p_guess(x);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_log1p_near(sign == 0 ? 0 : 1, u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
