/* tan(pi x) rounded once to binary64. */
#ifndef ASIF_MATH64_TANPI_H
#define ASIF_MATH64_TANPI_H

#include "tan_core.h"
#include "trig_turn.h"

/* The code nearest to tan(pi g), which is c or c + 1, for 0 < g < 1/2. The value is never the
 * midpoint between them. It is below 2^53, and neither g nor the midpoint has 2^11 bits after the
 * point. The masks also keep wrong arguments from asking for more. */
static inline __attribute__((noinline)) uint64_t asif_m64_tanpi_near(double g, uint64_t c) {
    uint64_t u = asif_m64_d2u(g);
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t f = u & 0xfffffffffffff;
    uint64_t m = e == 0 ? f : f | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_tanpi_above(m, (e == 0 ? 1074 : 1075 - e) & 2047, z.m >> 10,
                                         (uint32_t)(0 - z.e) & 2047);
    return c + side;
}

/* tan(pi g) for 2^-60 <= g < 1/2. */
static inline asif_m64_guess asif_m64_tanpi_guess(double g) {
    /* g = n/512 + d without error. */
    double n = rint(g * 512.0);
    double d = fma(n, -0x1p-9, g);
    asif_m64_dd p = asif_m64_two_prod(d, ASIF_M64_PI_HI);
    return asif_m64_tan_guess(p.hi, fma(d, ASIF_M64_PI_LO, p.lo), (uint32_t)(int)n);
}

static inline double as_if_tanpi_cr(double x) {
    uint64_t w = asif_m64_d2u(x);
    uint64_t u = w & 0x7fffffffffffffff;
    if (u >= 0x7ff0000000000000) return x - x;
    asif_m64_turn t = asif_m64_half_turns(asif_m64_u2d(u));
    /* An integer gives a zero. For an odd one it has the other sign. */
    if (t.f == 0.0) return asif_m64_u2d((w ^ (t.odd << 63)) & 0x8000000000000000);
    uint64_t sign = (w ^ asif_m64_d2u(t.f)) & 0x8000000000000000;
    double g = fabs(t.f);
    /* A pole. */
    if (g == 0.5) return asif_m64_u2d(sign | 0x7ff0000000000000);
    /* Below 2^-60 the first term is enough, for the tangent as for the sine. */
    asif_m64_guess r = g < 0x1p-60 ? asif_m64_sinpi_tiny(g) : asif_m64_tanpi_guess(g);
    if (r.sure != 0) return asif_m64_u2d(sign | r.c);
    uint64_t c = asif_m64_tanpi_near(g, r.c);
    return asif_m64_u2d(sign | c);
}

#endif
