/* The hyperbolic cosine, rounded once to binary64. */
#ifndef ASIF_MATH64_COSH_H
#define ASIF_MATH64_COSH_H

#include "hyper_near.h"

/* cosh(a) = (e^a + 1/e^a)/2 for 0 <= a <= 64. */
static inline asif_m64_dd asif_m64_cosh_dd(double a) {
    asif_m64_dd m = asif_m64_exp_dd(a);
    asif_m64_dd p = asif_m64_dd_add(m, asif_m64_dd_div((asif_m64_dd){1.0, 0.0}, m));
    return (asif_m64_dd){p.hi * 0.5, p.lo * 0.5};
}

static inline double as_if_cosh_cr(double x) {
    uint64_t u = asif_m64_d2u(x) & 0x7fffffffffffffff;
    /* Below 2^-27 the square term is less than half a unit in the last place. */
    if (u < 0x3e40000000000000) return 1.0;
    /* The last number with a finite result. */
    if (u > 0x408633ce8fb9f87d) {
        if (u > 0x7ff0000000000000) return x + x;
        return asif_m64_u2d(0x7ff0000000000000);
    }
    double a = asif_m64_u2d(u);
    asif_m64_guess r =
        a < 40.0 ? asif_m64_dd_near(asif_m64_cosh_dd(a), 69) : asif_m64_exp_far(a, 1);
    if (r.sure != 0) return asif_m64_u2d(r.c);
    uint64_t c = asif_m64_hyper_near(ASIF_M64_COSH, u, r.c);
    return asif_m64_u2d(c);
}

#endif
