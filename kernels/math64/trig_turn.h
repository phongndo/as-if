/* The common part of sinpi and cospi. */
#ifndef ASIF_MATH64_TRIG_TURN_H
#define ASIF_MATH64_TRIG_TURN_H

#include "trig_core.h"

/* pi in two parts. */
#define ASIF_M64_PI_HI 0x1.921fb54442d18p+1
#define ASIF_M64_PI_LO 0x1.1a62633145c07p-53

/* y = k + f for an integer k, which is odd or not, and |f| <= 1/2. */
typedef struct asif_m64_turn {
    double f;
    uint64_t odd;
} asif_m64_turn;

/* For a finite y >= 0. Both parts are exact. */
static inline asif_m64_turn asif_m64_half_turns(double y) {
    if (y >= 0x1p53) return (asif_m64_turn){0.0, 0};
    double k = rint(y);
    return (asif_m64_turn){y - k, (uint64_t)(int64_t)k & 1};
}

/* The code nearest to sin(pi g), or to cos(pi g), which is c or c + 1, for 0 < g < 1/2. The value is
 * never the midpoint between them. Only wrong arguments are not below 1, and the exact step could
 * run for years with them. */
static inline __attribute__((noinline)) uint64_t asif_m64_sinpi_near(uint32_t cosine, double g,
                                                                     uint64_t c) {
    uint64_t u = asif_m64_d2u(g);
    if (u >= 0x3ff0000000000000 || c >= 0x3ff0000000000000) return c;
    uint32_t e = (uint32_t)(u >> 52);
    uint64_t f = u & 0xfffffffffffff;
    uint64_t m = e == 0 ? f : f | 0x10000000000000;
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_sinpi_above(cosine, m, e == 0 ? 1074 : 1075 - e, z.m >> 10,
                                         (uint32_t)(-10 - z.e));
    return c + side;
}

/* sin(pi g) for 0 < g < 2^-60, from pi g * 2^1000. The cubic term is below 2^-118 of the result. */
static inline __attribute__((noinline)) asif_m64_guess asif_m64_sinpi_tiny(double g) {
    double t = g * 0x1p1000;
    asif_m64_dd p = asif_m64_two_prod(t, ASIF_M64_PI_HI);
    return asif_m64_sine_hard((asif_m64_dd){p.hi, fma(t, ASIF_M64_PI_LO, p.lo)}, -1000);
}

/* sin(pi g) for 2^-60 <= g <= 1/2, or cos(pi g) for 2^-29 <= g <= 1/2: the sine of
 * pi/2 - pi g. */
static inline asif_m64_guess asif_m64_sinpi_guess(uint32_t cosine, double g) {
    /* g = n/512 + d without error. */
    double n = rint(g * 512.0);
    double r = fma(n, -0x1p-9, g);
    uint32_t i = (uint32_t)(int)n;
    double d = cosine != 0 ? -r : r;
    uint32_t j = cosine != 0 ? 256 - i : i;
    asif_m64_dd p = asif_m64_two_prod(d, ASIF_M64_PI_HI);
    return asif_m64_sine_round(asif_m64_sine_core(p.hi, fma(d, ASIF_M64_PI_LO, p.lo), j));
}

#endif
