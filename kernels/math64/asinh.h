/* asinh(x) rounded once to binary64. */
#ifndef ASIF_MATH64_ASINH_H
#define ASIF_MATH64_ASINH_H

#include "arc_core.h"

/* ln(x + sqrt(x^2 + 1)) for 2^-26 <= x < 2^40. All sums are of positive numbers. */
static inline asif_m64_dd asif_m64_asinh_core(double x) {
    asif_m64_dd p = asif_m64_dd_add((asif_m64_dd){1.0, 0.0}, asif_m64_two_prod(x, x));
    return asif_m64_log_dd(asif_m64_dd_add((asif_m64_dd){x, 0.0}, asif_m64_dd_sqrt(p)));
}

static inline double as_if_asinh_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    if (u >= 0x7ff0000000000000) return x + x;
    /* Below 2^-26 the cubic term is less than half a unit in the last place. */
    if (u < 0x3e50000000000000) return x;
    /* From 2^40 on, asinh(x) - ln(2x) is less than 2^-82. */
    asif_m64_dd y = u < 0x4270000000000000 ? asif_m64_asinh_core(asif_m64_u2d(u))
                                           : asif_m64_ln_twice(u);
    /* From 1/2 on the error does not grow with the result. */
    asif_m64_guess r = asif_m64_dd_near(y, u < 0x3fe0000000000000 ? 64 : 70);
    if (r.sure != 0) return asif_m64_u2d((w ^ u) | r.c);
    uint64_t c = asif_m64_arc_near(ASIF_M64_SINH, u, r.c);
    return asif_m64_u2d((w ^ u) | c);
}

#endif
