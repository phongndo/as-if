/* The hyperbolic sine, rounded once to binary64. */
#ifndef ASIF_MATH64_SINH_H
#define ASIF_MATH64_SINH_H

#include "hyper_near.h"

/* sinh(a) = (m + m/(1 + m))/2 with m = e^a - 1, for 2^-54 <= a <= 64. No term cancels. */
static inline asif_m64_dd asif_m64_sinh_dd(double a) {
    asif_m64_dd m = asif_m64_expm1_core(a);
    asif_m64_dd n = asif_m64_dd_add((asif_m64_dd){1.0, 0.0}, m);
    asif_m64_dd p = asif_m64_dd_add(m, asif_m64_dd_div(m, n));
    return (asif_m64_dd){p.hi * 0.5, p.lo * 0.5};
}

static inline double as_if_sinh_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    /* Below 2^-26 the cubic term is less than half a unit in the last place. */
    if (u < 0x3e50000000000000) return x;
    /* The last number with a finite result. */
    if (u > 0x408633ce8fb9f87d) {
        if (u > 0x7ff0000000000000) return x + x;
        return asif_m64_u2d(sign | 0x7ff0000000000000);
    }
    double a = asif_m64_u2d(u);
    asif_m64_guess r =
        a < 40.0 ? asif_m64_dd_near(asif_m64_sinh_dd(a), 65) : asif_m64_exp_far(a, 1);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_hyper_near(ASIF_M64_SINH, u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
