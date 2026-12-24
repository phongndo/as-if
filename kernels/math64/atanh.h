/* atanh(x) rounded once to binary64. */
#ifndef ASIF_MATH64_ATANH_H
#define ASIF_MATH64_ATANH_H

#include "arc_core.h"

/* ln((1 + x)/(1 - x))/2 for 2^-27 <= x < 1. The sum and the difference are exact. */
static inline asif_m64_dd asif_m64_atanh_core(double x) {
    asif_m64_dd q = asif_m64_dd_div(asif_m64_fast_two_sum(1.0, x), asif_m64_fast_two_sum(1.0, -x));
    asif_m64_dd y = asif_m64_log_dd(q);
    return (asif_m64_dd){y.hi * 0.5, y.lo * 0.5};
}

static inline double as_if_atanh_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    if (u >= 0x3ff0000000000000)
        return asif_m64_u2d(u == 0x3ff0000000000000 ? w ^ 0x4000000000000000 : 0x7ff8000000000000);
    /* Below 2^-27 the cubic term is less than half a unit in the last place. */
    if (u < 0x3e40000000000000) return x;
    /* From 1/4 on the error does not grow with the result. */
    asif_m64_guess r = asif_m64_dd_near(asif_m64_atanh_core(asif_m64_u2d(u)),
                                        u < 0x3fd0000000000000 ? 64 : 70);
    if (r.sure != 0) return asif_m64_u2d((w ^ u) | r.c);
    uint64_t c = asif_m64_arc_near(ASIF_M64_TANH, u, r.c);
    return asif_m64_u2d((w ^ u) | c);
}

#endif
