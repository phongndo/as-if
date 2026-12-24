/* The natural logarithm of a double-double, for log1p, asinh, acosh and atanh. */
#ifndef ASIF_MATH64_LOG_DD_H
#define ASIF_MATH64_LOG_DD_H

#include "log_core.h"

/* ln(s.hi + s.lo) for s.hi from 2^-900 to 2^900 and |s.lo| <= 2^-50 s.hi, if the result is not
 * below 2^-28 in size. The error is at most 17/16 * 2^-72, and at most 17/16 * 2^-65 of the result,
 * even if s has a relative error of 2^-98. The second word is at most 2^-53 of the first one.
 *
 * This is ln(s.hi) + ln(1 + q) for q = s.lo/s.hi, and q^2/2 is too small to count. */
static inline asif_m64_dd asif_m64_log_dd(asif_m64_dd s) {
    uint64_t u = asif_m64_d2u(s.hi);
    asif_m64_scaled n =
        (asif_m64_scaled){(u & 0x000fffffffffffff) + 0x0010000000000000, (u >> 52) + 51};
    asif_m64_dd y = asif_m64_ln(n);
    return asif_m64_fast_two_sum(y.hi, y.lo + s.lo / s.hi);
}

#endif
