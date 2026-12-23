/* sin(x) rounded once to binary64. */
#ifndef ASIF_MATH64_SIN_H
#define ASIF_MATH64_SIN_H

#include "trig_reduce.h"

static inline double as_if_sin_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    if (u >= 0x7ff0000000000000) return x - x;
    /* Below 2^-26 the cubic term is less than half a unit in the last place. */
    if (u < 0x3e50000000000000) return x;
    asif_m64_angle t = asif_m64_quarter_turns(0, u);
    uint64_t sign = (w ^ (uint64_t)t.q << 62) & 0x8000000000000000;
    asif_m64_guess r = asif_m64_sine_round(asif_m64_sine_core(t.r.hi, t.r.lo, t.j));
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_trig_near(0, u, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
