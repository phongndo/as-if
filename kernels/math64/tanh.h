/* The hyperbolic tangent, rounded once to binary64. */
#ifndef ASIF_MATH64_TANH_H
#define ASIF_MATH64_TANH_H

#include "hyper_near.h"

/* tanh(a) = m/(2 + m) with m = e^(2a) - 1, for 2^-55 <= a <= 32. */
static inline asif_m64_dd asif_m64_tanh_dd(double a) {
    asif_m64_dd m = asif_m64_expm1_core(a + a);
    return asif_m64_dd_div(m, asif_m64_dd_add((asif_m64_dd){2.0, 0.0}, m));
}

static inline double as_if_tanh_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    /* Below 2^-27 the cubic term is less than half a unit in the last place. */
    if (u < 0x3e40000000000000) return x;
    double a = asif_m64_u2d(u);
    if (!(a < 20.0)) {
        if (u > 0x7ff0000000000000) return x + x;
        return asif_m64_u2d(sign | 0x3ff0000000000000);
    }
    asif_m64_guess r = asif_m64_dd_near(asif_m64_tanh_dd(a), 65);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_hyper_near(ASIF_M64_TANH, u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
