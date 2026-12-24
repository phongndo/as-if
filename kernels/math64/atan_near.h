/* The last step of atan and atan2 next to a midpoint. */
#ifndef ASIF_MATH64_ATAN_NEAR_H
#define ASIF_MATH64_ATAN_NEAR_H

#include "round.h"
#include "trig_side.h"

/* The code nearest to the angle of the point (d, m * 2^k), or of (-d, m * 2^k) with `left`, which
 * is c or c + 1, for 2^52 <= m, d < 2^53 and |k| <= 64. The angle is never the midpoint between
 * them. The mask bounds the work: a wrong c, as another rounding mode could give, might ask for
 * 2^32 bits. */
static inline __attribute__((noinline)) uint64_t asif_m64_atan2_near(uint64_t m, uint64_t d, int k,
                                                                     uint32_t left, uint64_t c) {
    asif_m64_point z = asif_m64_mid(c);
    uint32_t side = asif_m64_atan2_above(m, k < 0 ? (uint32_t)-k : 0, d, k < 0 ? 0 : (uint32_t)k,
                                         left, z.m >> 10, (uint32_t)(-10 - z.e) & 2047);
    return c + side;
}

#endif
