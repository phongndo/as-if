// Independent RMSNorm scale references for k ones and n-k zeros.
// All operands here are well inside the IEEE normal exponent range or zero.
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static unsigned bits(mpfr_srcptr x) {
    float v = mpfr_get_flt(x, MPFR_RNDN);
    uint32_t w;
    memcpy(&w, &v, 4);
    return w;
}

// Directly round 1/sqrt(k/n + eps) using opposite bounds on its argument.
// Increase precision until the two endpoints imply the same binary32 word.
static int direct(unsigned k, unsigned n, mpfr_srcptr eps, unsigned *answer) {
    mpfr_t lo, hi;
    mpfr_inits2(64, lo, hi, (mpfr_ptr)0);
    int ok = 0;
    for (int p = 64; p <= 1024; p *= 2) {
        mpfr_set_prec(lo, p);
        mpfr_set_prec(hi, p);
        mpfr_set_ui(lo, k, MPFR_RNDN);
        mpfr_div_ui(hi, lo, n, MPFR_RNDU);
        mpfr_div_ui(lo, lo, n, MPFR_RNDD);
        mpfr_add(lo, lo, eps, MPFR_RNDD);
        mpfr_add(hi, hi, eps, MPFR_RNDU);
        mpfr_rec_sqrt(lo, lo, MPFR_RNDU);
        mpfr_rec_sqrt(hi, hi, MPFR_RNDD);
        if (bits(lo) == bits(hi)) {
            *answer = bits(lo);
            ok = 1;
            break;
        }
    }
    mpfr_clears(lo, hi, (mpfr_ptr)0);
    return ok;
}

int main(void) {
    _Static_assert(sizeof(float) == 4, "binary32 storage");
    const int widths[] = {1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2304};
    mpfr_t eps, m, t, s, arg;
    mpfr_inits2(24, eps, m, t, s, (mpfr_ptr)0);
    mpfr_init2(arg, 53);
    for (size_t i = 0; i < sizeof widths / sizeof widths[0]; ++i) {
        unsigned n = widths[i];
        for (unsigned e = 0; e < 2; ++e) {
            mpfr_set_ui(eps, e, MPFR_RNDN);
            mpfr_div_ui(eps, eps, 1000000, MPFR_RNDN);
            for (unsigned k = 1; k <= n; ++k) {
                unsigned exact;
                if (!direct(k, n, eps, &exact))
                    return 2;
                mpfr_set_ui(arg, k, MPFR_RNDN);
                mpfr_div_ui(arg, arg, n, MPFR_RNDN);
                mpfr_set(m, arg, MPFR_RNDN);
                mpfr_add(m, m, eps, MPFR_RNDN);
                mpfr_sqrt(s, m, MPFR_RNDN);
                mpfr_ui_div(s, 1, s, MPFR_RNDN);
                mpfr_rec_sqrt(t, m, MPFR_RNDN);
                printf("%u %u %08x %08x %08x %08x\n", n, k, bits(eps), bits(s), bits(t), exact);
            }
        }
    }
    mpfr_clears(arg, eps, m, t, s, (mpfr_ptr)0);
    return fflush(stdout) != 0;
}
