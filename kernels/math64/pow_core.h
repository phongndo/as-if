/* The fast path of pow: ln(x) with 11 more bits than asif_m64_ln, and e^t for a t in two words. */
#ifndef ASIF_MATH64_POW_CORE_H
#define ASIF_MATH64_POW_CORE_H

#include "dd.h"
#include "dd_round.h"
#include "exp_core.h"
#include "log_core.h"

/* -r/4 + r^2/5 - r^3/6 + ... + r^8/11, for p near r^2. Its error is at most 0.261 * 2^-53 * |r|. */
static inline double asif_m64_pow_tail(double r, double p) {
    double a = fma(r, -0x1.5555555555555p-3, 0x1.999999999999ap-3);
    double b = fma(r, -0.125, 0x1.2492492492492p-3);
    double c = fma(r, -0x1.999999999999ap-4, 0x1.c71c71c71c71cp-4);
    double d = fma(p * p, fma(p, 0x1.745d1745d1746p-4, c), fma(p, b, a));
    return fma(r, -0.25, p * d);
}

/* ln(x) for x != 1 as asif_m64_ln takes it. The error is at most 9/8 * 2^-76 of ln(x).
 *
 * ln(1 + r) = r - r^2/2 + r^3 * (1/3 - r/4 + ...). The sums of the high words of these terms are
 * exact. In 1/3 - r/4 + ... only the part after 1/3 has an error that counts. */
static inline asif_m64_dd asif_m64_pow_ln(asif_m64_scaled n) {
    asif_m64_ln_parts a = asif_m64_ln_reduce(n);
    double r = a.r;
    asif_m64_dd p = asif_m64_two_prod(r, r);
    asif_m64_dd q = asif_m64_fast_two_sum(0x1.5555555555555p-2, asif_m64_pow_tail(r, p.hi));
    asif_m64_dd c = asif_m64_two_prod(r, p.hi);
    asif_m64_dd c3 = (asif_m64_dd){c.hi, fma(r, p.lo, c.lo)};
    asif_m64_dd d = asif_m64_dd_mul(c3, (asif_m64_dd){q.hi, q.lo + 0x1.5555555555555p-56});
    asif_m64_dd s = asif_m64_fast_two_sum(a.w, r);
    asif_m64_dd t = asif_m64_fast_two_sum(s.hi, -(p.hi * 0.5));
    asif_m64_dd u = asif_m64_fast_two_sum(t.hi, d.hi);
    double low = (s.lo + t.lo) + (u.lo + (d.lo + (a.v - p.lo * 0.5)));
    return asif_m64_fast_two_sum(u.hi, low);
}

/* The rounding of e^t for -745.2 <= t.hi <= 709.8 and |t.lo| <= 2^-50 |t.hi|, or both neighbors.
 * t may have an error of 0.82 * 2^-66. */
static inline asif_m64_guess asif_m64_pow_exp(asif_m64_dd t) {
    /* t = k*ln(2)/128 + r as in exp. */
    double k = rint(t.hi * 0x1.71547652b82fep+7);
    int n = (int)k;
    asif_m64_dd r = asif_m64_fast_two_sum(t.hi - k * 0x1.62e42fefap-8,
                                          fma(k, -0x1.cf79abc9e3b3ap-47, t.lo));
    asif_m64_dd p = asif_m64_exp_core(r.hi, r.lo, (uint32_t)n & 127);
    int e = n >> 7;
    if (e < -1021) return asif_m64_dd_code(p, e, 66);
    /* The result has the exponent of p.hi, plus e. All codes from infinity on mean an overflow. */
    asif_m64_guess g = asif_m64_dd_near(p, 66);
    uint64_t c = g.c + ((uint64_t)(int64_t)e << 52);
    if (c >= 0x7ff0000000000000) return (asif_m64_guess){0x7ff0000000000000, 1};
    return (asif_m64_guess){c, g.sure};
}

#endif
