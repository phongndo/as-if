/* The natural logarithm of a binary64 number, correctly rounded. */
#ifndef ASIF_MATH64_LOG_H
#define ASIF_MATH64_LOG_H

#include "log_round.h"

static inline double as_if_log_cr(double x) {
    uint64_t u = asif_m64_d2u(x);
    if (u - 1 >= 0x7fefffffffffffff) return asif_m64_log_special(u);
    if (u == 0x3ff0000000000000) return 0.0;
    asif_m64_scaled n = asif_m64_normalize(u);
    asif_m64_dd y = asif_m64_ln(n);
    /* The error of y.hi + y.lo is less than d. If both ends round alike, that is the result. */
    double d = fabs(y.hi) * 0x1p-64;
    if (d > 0x1p-71) d = 0x1p-71;
    double r = y.hi + (y.lo - d);
    if (r == y.hi + (y.lo + d)) return r;
    return asif_m64_log_exact(y.hi, y.lo, n, 0, 0);
}

#endif
