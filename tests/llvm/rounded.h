#ifndef AS_IF_TEST_ROUNDED_H
#define AS_IF_TEST_ROUNDED_H

#include <fenv.h>
#include <float.h>
#include <math.h>
#include <mpfr.h>
#include <stdlib.h>

// Single-threaded native fixture oracle for each elementary operation.
// Use MPFR's target precision and exponent range, including gradual
// underflow via the original ternary result. See the MPFR manual section
// on exception-related functions, mpfr_subnormalize. An arbitrary fixed
// extra precision followed by a cast can double round at a comparison cut.
typedef int (*unary_op)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);

static double rounded(unary_op op, double x, int single) {
    const mpfr_exp_t emin = mpfr_get_emin(), emax = mpfr_get_emax();
    mpfr_t in, out;
    const int p = single ? 24 : 53;
    mpfr_init2(in, p);
    mpfr_init2(out, p);
    if (mpfr_set_emin(single ? -148 : -1073) || mpfr_set_emax(single ? 128 : 1024) ||
        mpfr_set_d(in, x, MPFR_RNDN))
        abort();
    int direction = op(out, in, MPFR_RNDN);
    mpfr_subnormalize(out, direction, MPFR_RNDN);
    double result = mpfr_get_d(out, MPFR_RNDN);
    mpfr_clear(in);
    mpfr_clear(out);
    if (mpfr_set_emin(emin) || mpfr_set_emax(emax))
        abort();
    return result;
}

static void check_rounding(void) {
    _Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 &&
                   FLT_MAX_EXP == 128 && DBL_MAX_EXP == 1024 && FLT_EVAL_METHOD == 0,
                   "the test needs binary32 and binary64 operations");
    // A tie to zero, the next input above it, a negative zero, overflow
    // and a decision where the historical long-double oracle failed.
    if (fegetround() != FE_TONEAREST ||
        rounded(mpfr_exp2, -150.0, 1) != 0.0 ||
        rounded(mpfr_exp2, nextafterf(-150.0f, 0.0f), 1) != 0x1p-149 ||
        rounded(mpfr_exp2, -1075.0, 0) != 0.0 ||
        rounded(mpfr_exp2, nextafter(-1075.0, 0.0), 0) != 0x1p-1074 ||
        !signbit(rounded(mpfr_tanh, -0.0, 0)) ||
        rounded(mpfr_exp2, 128.0, 1) != INFINITY ||
        rounded(mpfr_exp, -0x1.0000000000001p-54, 0) != 0x1.fffffffffffffp-1 ||
        rounded(mpfr_exp, -0x1p-54, 0) != 1.0)
        abort();
}

#endif
