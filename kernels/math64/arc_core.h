/* The parts that asinh, acosh and atanh share. */
#ifndef ASIF_MATH64_ARC_CORE_H
#define ASIF_MATH64_ARC_CORE_H

#include "dd.h"
#include "dd_round.h"
#include "hyper_side.h"
#include "log_dd.h"

/* ln(2x) for the number x with the word u, 2^40 <= x. The error is at most 2^-75 of it. */
static inline asif_m64_dd asif_m64_ln_twice(uint64_t u) {
    asif_m64_dd y = asif_m64_ln(asif_m64_normalize(u));
    asif_m64_dd two = (asif_m64_dd){ASIF_M64_LN2_HI, ASIF_M64_LN2_LO};
    return asif_m64_dd_norm(asif_m64_dd_add(y, two));
}

/* The code nearest to y, which is c or c + 1, for the y > 0 where the function `kind` has the value
 * x with the word u: the sinh, cosh or tanh of y. The midpoint between c and c + 1 is above y if
 * the function is above x there. It is never equal to x. */
static inline __attribute__((noinline)) uint64_t asif_m64_arc_near(uint32_t kind, uint64_t u,
                                                                   uint64_t c) {
    asif_m64_scaled x = asif_m64_normalize(u);
    asif_m64_point y = asif_m64_mid(c);
    uint32_t above = asif_m64_hyper_above(kind, y.m, (uint32_t)(0 - y.e) & 2047, x.m << 11,
                                          (int)((uint32_t)x.e - 1137));
    return c + (above ^ 1);
}

#endif
