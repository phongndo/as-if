/* cos(pi x) rounded once to binary64. */
#ifndef ASIF_MATH64_COSPI_H
#define ASIF_MATH64_COSPI_H

#include "trig_turn.h"

static inline double as_if_cospi_cr(double x) {
    uint64_t u = asif_m64_d2u(x) & 0x7fffffffffffffff;
    if (u >= 0x7ff0000000000000) return x - x;
    asif_m64_turn t = asif_m64_half_turns(asif_m64_u2d(u));
    double g = fabs(t.f);
    /* Half of an odd integer gives +0: rint takes the even neighbor, so t.odd is 0. */
    uint64_t sign = t.odd << 63;
    /* cos(pi g) > 1 - 2^-55 */
    if (g < 0x1p-29) return asif_m64_u2d(sign | 0x3ff0000000000000);
    asif_m64_guess r = asif_m64_sinpi_guess(1, g);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_sinpi_near(1, g, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
