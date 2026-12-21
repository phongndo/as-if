// Private reference symbols for retained norm calls in compiler tests.
// Link only after rewriting IR. Keep the system libm bindings untouched.
#include <math.h>
#include <mpfr.h>
#include <stdlib.h>

static double norm(double x, double y, double z, int single) {
    if (isinf(x) || isinf(y) || isinf(z)) return INFINITY;
    if (isnan(x) || isnan(y) || isnan(z)) return NAN;
    // For three binary64 squares in units of 2^-2148, the sum is
    // below 3*2^(2048+2148). Every addition must be exact.
    mpfr_t sum, term, t, root;
    mpfr_init2(sum, 4224);
    mpfr_init2(term, 106);
    mpfr_init2(t, 53);
    mpfr_init(root);
    mpfr_set_zero(sum, 1);
    double inputs[] = {x, y, z};
    for (unsigned i = 0; i < 3; i++) {
        if (mpfr_set_d(t, inputs[i], MPFR_RNDN) ||
            mpfr_sqr(term, t, MPFR_RNDN) ||
            mpfr_add(sum, sum, term, MPFR_RNDN))
            abort();
    }
    for (int prec = 128; prec <= 8192; prec *= 2) {
        mpfr_set_prec(root, prec);
        mpfr_sqrt(root, sum, MPFR_RNDD);
        double lo = single ? mpfr_get_flt(root, MPFR_RNDN) : mpfr_get_d(root, MPFR_RNDN);
        mpfr_sqrt(root, sum, MPFR_RNDU);
        double hi = single ? mpfr_get_flt(root, MPFR_RNDN) : mpfr_get_d(root, MPFR_RNDN);
        if (lo == hi) {
            mpfr_clears(sum, term, t, root, (mpfr_ptr)0);
            return lo;
        }
    }
    abort();
}

float ref_hypotf(float x, float y) { return (float)norm(x, y, 0, 1); }
double ref_hypot(double x, double y) { return norm(x, y, 0, 0); }
float ref_hypot3f(float x, float y, float z) { return (float)norm(x, y, z, 1); }
double ref_hypot3(double x, double y, double z) { return norm(x, y, z, 0); }
