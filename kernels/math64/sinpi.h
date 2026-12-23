/* sin(pi x) rounded once to binary64. */
#ifndef ASIF_MATH64_SINPI_H
#define ASIF_MATH64_SINPI_H

#include "trig_turn.h"

static inline double as_if_sinpi_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    if (u >= 0x7ff0000000000000) return x - x;
    asif_m64_turn t = asif_m64_half_turns(asif_m64_u2d(u));
    /* An integer gives a zero with its sign. */
    if (t.f == 0.0) return asif_m64_u2d(w & 0x8000000000000000);
    uint64_t sign = (w ^ asif_m64_d2u(t.f) ^ (t.odd << 63)) & 0x8000000000000000;
    double g = fabs(t.f);
    asif_m64_guess r = g < 0x1p-60 ? asif_m64_sinpi_tiny(g) : asif_m64_sinpi_guess(0, g);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_sinpi_near(0, g, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
