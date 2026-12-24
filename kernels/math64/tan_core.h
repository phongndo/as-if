/* The common part of tan and tanpi: the tangent of an angle in the first quarter turn. */
#ifndef ASIF_MATH64_TAN_CORE_H
#define ASIF_MATH64_TAN_CORE_H

#include "dd.h"
#include "dd_round.h"
#include "tan_side.h"
#include "trig_core.h"

/* tan(pi j/512 + x + y) with a relative error below 9/10 * 2^-65, for j <= 256, |x| <= 0.003068
 * and |y| <= 2^-51 |x|. Here x >= 2^-64 for j = 0 and x <= -2^-64 for j = 256, so the angle is not
 * close to an end of the quarter turn. Sine and cosine then have a small relative error, and so has
 * the quotient, which lies between 2^-64 and 2^64. */
static inline asif_m64_guess asif_m64_tan_guess(double x, double y, uint32_t j) {
    asif_m64_dd s = asif_m64_dd_norm(asif_m64_sine_core(x, y, j));
    asif_m64_dd c = asif_m64_dd_norm(asif_m64_sine_core(-x, -y, 256 - j));
    return asif_m64_dd_near(asif_m64_dd_div(s, c), 65);
}

#endif
