/* acosh(x) rounded once to binary64. */
#ifndef ASIF_MATH64_ACOSH_H
#define ASIF_MATH64_ACOSH_H

#include "arc_core.h"

/* ln(x + sqrt((x + 1) * (x - 1))) for 1 < x < 2^40. The difference is exact. */
static inline asif_m64_dd asif_m64_acosh_core(double x) {
    asif_m64_dd p = asif_m64_dd_mul_d(asif_m64_two_sum(x, 1.0), x - 1.0);
    return asif_m64_log_dd(asif_m64_dd_add((asif_m64_dd){x, 0.0}, asif_m64_dd_sqrt(p)));
}

/* acosh of a word that is not a finite number above 1. */
static inline double asif_m64_acosh_special(uint64_t u) {
    if (u == 0x3ff0000000000000) return 0.0;
    if (u == 0x7ff0000000000000) return asif_m64_u2d(u);
    return asif_m64_u2d(0x7ff8000000000000);
}

static inline double as_if_acosh_cr(double x) {
    uint64_t u = asif_m64_d2u(x);
    if (u - 0x3ff0000000000001 >= 0x3fffffffffffffff) return asif_m64_acosh_special(u);
    /* From 2^40 on, ln(2x) - acosh(x) is less than 2^-81. */
    asif_m64_dd y = u < 0x4270000000000000 ? asif_m64_acosh_core(x) : asif_m64_ln_twice(u);
    /* From x = 9/8 on the result is above 0.49, and the error does not grow with it. */
    asif_m64_guess r = asif_m64_dd_near(y, u < 0x3ff2000000000000 ? 64 : 70);
    if (r.sure != 0) return asif_m64_u2d(r.c);
    uint64_t c = asif_m64_arc_near(ASIF_M64_COSH, u, r.c);
    return asif_m64_u2d(c);
}

#endif
