/* atan2(y, x) rounded once to binary64.
 *
 * With |y| = m 2^i, |x| = d 2^j and k = i - j the angle is that of the point (d, m 2^k). For
 * |k| < 64 this scaled point goes through asif_m64_atan_core. An angle next to pi/2 or pi has the
 * same rounding as these. A tiny angle is just below the quotient q = m 2^k/d, by less than 2^-120
 * of it. In units of 2^(k - 66), 1/d or more lies between q and the next lower integer, and this is
 * more than 2^-120 q. So the angle is above that integer, and at most one above it. */
#ifndef ASIF_MATH64_ATAN2_H
#define ASIF_MATH64_ATAN2_H

#include "atan_core.h"
#include "atan_near.h"

/* The code nearest to a number that is below q = m * 2^k/d by less than 2^-120 of it, for
 * 2^52 <= m, d < 2^53. The integer v is the largest one below q * 2^(66 - k), and no midpoint lies
 * strictly between v and v + 1. */
static inline uint64_t asif_m64_atan2_tiny(uint64_t m, uint64_t d, int k) {
    unsigned __int128 v = (((unsigned __int128)m << 66) - 1) / d;
    return asif_m64_nearest(v, k - 66);
}

/* The code of the same angle if one of the arguments is a zero or an infinity. */
static inline uint64_t asif_m64_atan2_limit(uint64_t b, uint64_t a, uint32_t left) {
    if (b == 0x7ff0000000000000 && a == 0x7ff0000000000000)
        return left != 0 ? 0x4002d97c7f3321d2 : 0x3fe921fb54442d18;
    if (b == 0 || a == 0x7ff0000000000000) return left != 0 ? 0x400921fb54442d18 : 0;
    return 0x3ff921fb54442d18;
}

/* The code nearest to the angle of the point (d, m * 2^k), or of (-d, m * 2^k) with `left`, for
 * 2^52 <= m, d < 2^53. */
static inline uint64_t asif_m64_atan2_angle(uint64_t m, uint64_t d, int k, uint32_t left) {
    if (k > 60) return 0x3ff921fb54442d18;
    if (k < -61) return left != 0 ? 0x400921fb54442d18 : asif_m64_atan2_tiny(m, d, k);
    double v = asif_m64_u2d(m + ((uint64_t)(int64_t)(k + 1022) << 52));
    double u = asif_m64_u2d(d + 0x3fe0000000000000);
    asif_m64_dd p = asif_m64_atan_core((asif_m64_dd){v, 0.0}, (asif_m64_dd){u, 0.0}, left);
    asif_m64_guess r = asif_m64_dd_near(p, 67);
    if (r.sure != 0) return r.c;
    return asif_m64_atan2_near(m, d, k, left, r.c);
}

static inline double as_if_atan2_cr(double y, double x) {
    uint64_t b = asif_m64_d2u(y) & 0x7fffffffffffffff;
    uint64_t a = asif_m64_d2u(x) & 0x7fffffffffffffff;
    uint64_t sign = asif_m64_d2u(y) & 0x8000000000000000;
    uint32_t left = (uint32_t)(asif_m64_d2u(x) >> 63);
    if (b - 1 >= 0x7fefffffffffffff || a - 1 >= 0x7fefffffffffffff) {
        if (b > 0x7ff0000000000000 || a > 0x7ff0000000000000) return x + y;
        return asif_m64_u2d(asif_m64_atan2_limit(b, a, left) | sign);
    }
    asif_m64_scaled n = asif_m64_normalize(b);
    asif_m64_scaled d = asif_m64_normalize(a);
    uint64_t c = asif_m64_atan2_angle(n.m, d.m, (int)n.e - (int)d.e, left);
    return asif_m64_u2d(c | sign);
}

#endif
