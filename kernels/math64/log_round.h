/* The last step of log and log2: from hi + lo to the rounded logarithm. */
#ifndef ASIF_MATH64_LOG_ROUND_H
#define ASIF_MATH64_LOG_ROUND_H

#include "ln_side.h"
#include "log_core.h"
#include "round.h"

/* The logarithm of a word that is not a positive finite number. */
static inline double asif_m64_log_special(uint64_t u) {
    if (u << 1 == 0) return asif_m64_u2d(0xfff0000000000000);
    if (u == 0x7ff0000000000000) return asif_m64_u2d(u);
    return asif_m64_u2d(0x7ff8000000000000);
}

/* The rounded logarithm of x = n.m * 2^(n.e - 1126) to the base mb/2^57 * 2^eb, or e if mb = 0. It
 * is hi + lo up to the part 2^-64 of its size. An exact comparison with the midpoint decides. The
 * logarithm must not be a midpoint. */
static inline double asif_m64_log_exact(double hi, double lo, asif_m64_scaled n, uint64_t mb,
                                        int eb) {
    uint64_t sign = asif_m64_d2u(hi) & 0x8000000000000000;
    asif_m64_fix a = asif_m64_to_fix(asif_m64_u2d(asif_m64_d2u(hi) ^ sign),
                                     asif_m64_u2d(asif_m64_d2u(lo) ^ sign));
    unsigned __int128 d = a.v >> 64;
    uint64_t c = asif_m64_nearest(a.v - d, a.e);
    if (c == asif_m64_nearest(a.v + d, a.e)) return asif_m64_u2d(sign + c);
    asif_m64_point y = asif_m64_mid(c);
    uint32_t minus = (uint32_t)(sign >> 63);
    /* Whether the power with the exponent y or -y is above x. */
    uint32_t above = asif_m64_ln_side(minus, y.m, (uint32_t)(0 - y.e), mb, eb, n.m << 5,
                                      (int)((uint32_t)n.e - 1074));
    if (above == minus) c = c + 1;
    return asif_m64_u2d(sign + c);
}

#endif
