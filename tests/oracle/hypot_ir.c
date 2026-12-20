// Library calls retained by the LLVM pass use this MPFR reference.
// The expected comparison bits come from a separate integer calculation.
#include <inttypes.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "hypot-probes.h"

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

static float f32(uint32_t w) {
    float x;
    memcpy(&x, &w, sizeof x);
    return x;
}
static double f64(uint64_t w) {
    double x;
    memcpy(&x, &w, sizeof x);
    return x;
}

int main(void) {
    uint64_t x, y, z, t;
    unsigned idx, want, count = 0, wrong = 0;
    while (scanf("%u", &idx) == 1) {
        if (idx == UINT32_MAX)
            return scanf("%u", &want) != 1 || want != count || !count ||
                   scanf("%u", &idx) != EOF || ferror(stdin) || wrong;
        if (scanf("%" SCNx64 " %" SCNx64 " %" SCNx64 " %" SCNx64 " %x",
                 &x, &y, &z, &t, &want) != 5) return 2;
        uint32_t got;
        if (idx < sizeof checks32 / sizeof *checks32)
            got = checks32[idx](f32(x), f32(y), f32(z), f32(t));
        else {
            unsigned i = idx - sizeof checks32 / sizeof *checks32;
            if (i >= sizeof checks64 / sizeof *checks64) return 2;
            got = checks64[i](f64(x), f64(y), f64(z), f64(t));
        }
        if (got != want && ++wrong <= 8)
            printf("probe=%u x=%" PRIx64 " y=%" PRIx64 " z=%" PRIx64
                   " t=%" PRIx64 " got=%02x want=%02x\n",idx,x,y,z,t,got,want);
        ++count;
    }
    return 2;
}
