// defect: + s.lo / s.hi => - s.lo / s.hi
// defect: s.lo / s.hi => s.lo
// defect: (u >> 52) + 51 => (u >> 52) + 52
// defect: asif_m64_fast_two_sum(y.hi, => asif_m64_two_prod(y.hi,
// defect log_core.h: 0x1.ef35793c7673p-45 => 0x1.ef3579p-45
// undefined [out of bounds]: + 0x0010000000000000 => + 0x0030000000000000
/* The logarithm of a double-double: both bounds of its error, and the size of the second word. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/log_dd.h"

/* The largest errors, in units of 2^-72, and of 2^-65 of the result. */
static double most, most_relative;

static void one(double hi, double lo) {
    const uint64_t in[] = {D2U(hi), D2U(lo)};
    mpfr_t x, l, e;
    mpfr_inits2(400, x, l, e, (mpfr_ptr)0);
    mpfr_set_d(x, hi, MPFR_RNDN);
    mpfr_add_d(x, x, lo, MPFR_RNDN);
    mpfr_log(l, x, MPFR_RNDN);
    if (mpfr_cmpabs_ui(l, 0) != 0 && mpfr_get_exp(l) >= -27) {
        note("log_dd", in, 2);
        asif_m64_dd y = asif_m64_log_dd((asif_m64_dd){hi, lo});
        mpfr_set_d(e, y.hi, MPFR_RNDN);
        mpfr_add_d(e, e, y.lo, MPFR_RNDN);
        mpfr_sub(e, e, l, MPFR_RNDN);
        mpfr_abs(e, e, MPFR_RNDN);
        double absolute = mpfr_get_d(e, MPFR_RNDU) * 0x1p72;
        mpfr_div(e, e, l, MPFR_RNDN);
        double relative = fabs(mpfr_get_d(e, MPFR_RNDU)) * 0x1p65;
        if (absolute > most) most = absolute;
        if (relative > most_relative) most_relative = relative;
        tested++;
        int ok = absolute <= 1.0625 && relative <= 1.0625 && fabs(y.lo) <= fabs(y.hi) * 0x1p-53;
        if (!ok && wrong++ < 10)
            printf("log_dd(%a, %a): %g units, %g relative ones\n", hi, lo, absolute, relative);
    }
    mpfr_clears(x, l, e, (mpfr_ptr)0);
}

/* A second word of at most 2^-50 of the first one. */
static double second(double hi) {
    uint64_t r = rng();
    if (r % 8 == 0) return 0.0;
    double part = ldexp((double)(rng() >> 11) * 0x1p-53, -50 - (int)((r >> 3) % 60));
    return r >> 63 ? hi * part : -hi * part;
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    for (int i = -900; i < 900; i++) {
        one(ldexp(1.0, i), 0.0);
        one(ldexp(1.0, i), ldexp(1.0, i - 50));
        one(ldexp(1.0, i), -ldexp(1.0, i - 50));
    }
    for (unsigned long long i = 0; i < n; i++) {
        double m = 1.0 + (double)(rng() >> 12) * 0x1p-52;
        double far = ldexp(m, (int)(rng() % 1800) - 900);
        one(far, second(far));
        double step = ldexp(m, -1 - (int)(rng() % 27));
        double close = rng() & 1 ? 1.0 + step : 1.0 - step;
        if (close > 0) one(close, second(close));
        double cell = 0.5 + (double)(rng() % 129) / 128 + ldexp((double)(int64_t)rng(), -63 - 45);
        one(cell, second(cell));
    }
    printf("log_dd: at most %.4f * 2^-72, and %.4f * 2^-65 of the result\n", most, most_relative);
    return report("log_dd", n);
}
