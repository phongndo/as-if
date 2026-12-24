/* e^x - 1 rounded once to binary64. */
#ifndef ASIF_MATH64_EXPM1_H
#define ASIF_MATH64_EXPM1_H

#include "hyper_near.h"

/* The code nearest to |e^x - 1|, or a neighbor, for 2^-54 <= |x|, -39 <= x and e^x < 2^1024. */
static inline asif_m64_guess asif_m64_expm1_guess(double x) {
    if (x >= 64.0) return asif_m64_exp_far(x, 0);
    asif_m64_dd p = asif_m64_expm1_core(x);
    return asif_m64_dd_near((asif_m64_dd){x < 0.0 ? -p.hi : p.hi, x < 0.0 ? -p.lo : p.lo}, 65);
}

static inline double as_if_expm1_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    uint64_t sign = w & 0x8000000000000000;
    /* Below 2^-54 the square term is less than half a unit in the last place. */
    if (u < 0x3c90000000000000) return x;
    if (!(x >= -39.0 && x <= 0x1.62e42fefa39efp+9)) {
        if (x > 0.0) return asif_m64_u2d(0x7ff0000000000000);
        if (x < 0.0) return -1.0;
        return x + x;
    }
    asif_m64_guess r = asif_m64_expm1_guess(x);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_hyper_near(sign == 0 ? ASIF_M64_EXPM1 : ASIF_M64_REST, u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
