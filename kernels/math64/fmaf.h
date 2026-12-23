/* x*y + z rounded once to binary32, without a fused operation of that format.
 *
 * The product is exact in binary64. The sum is rounded to odd there: 53 bits exceed 24 by enough
 * that the second rounding is the only one that counts. */
#ifndef ASIF_MATH64_FMAF_H
#define ASIF_MATH64_FMAF_H

#include "base.h"

static inline float as_if_fmaf_cr(float x, float y, float z) {
    double p = (double)x * (double)y;
    asif_m64_dd s = asif_m64_two_sum(p, (double)z);
    uint64_t u = asif_m64_d2u(s.hi);
    /* The test fails for a NaN, which `lo` is when `hi` is not finite. */
    if (fabs(s.lo) > 0.0 && (u & 1) == 0) {
        if ((s.hi > 0.0) == (s.lo > 0.0)) u = u + 1;
        else u = u - 1;
    }
    return (float)asif_m64_u2d(u);
}

#endif
