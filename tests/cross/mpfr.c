/* Independent check on binary32.py. Exact binary32 products and sums
 * (including the entire exponent span of one FMA) fit 512 bits. For
 * division and roots require both directed endpoints to round alike. */
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <mpfr.h>

_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && FLT_MAX_EXP == 128 &&
               FLT_MIN_EXP == -125 && sizeof(float) == 4, "binary32 required");

static void set_word(mpfr_ptr y, uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof x);
    mpfr_set_flt(y, x, MPFR_RNDN);
}

static uint32_t bits(mpfr_srcptr x) {
    float f = mpfr_get_flt(x, MPFR_RNDN);
    uint32_t u;
    memcpy(&u, &f, sizeof u);
    return u;
}

#define INTERVAL(op, ...) do { \
    op(y, __VA_ARGS__, MPFR_RNDD); \
    op(z, __VA_ARGS__, MPFR_RNDU); \
    if (bits(y) != bits(z) && !(mpfr_nan_p(y) && mpfr_nan_p(z))) return 2; \
    printf("%08" PRIx32 " ", bits(y)); \
} while (0)

int main(void) {
    mpfr_t a, b, c, y, z;
    mpfr_inits2(512, a, b, c, y, z, (mpfr_ptr)0);
    uint32_t u, v, w;
    int n;
    while ((n = scanf("%" SCNx32 "%" SCNx32 "%" SCNx32, &u, &v, &w)) == 3) {
        set_word(a, u);
        set_word(b, v);
        set_word(c, w);
        INTERVAL(mpfr_div, a, b);
        INTERVAL(mpfr_sqrt, a);
        /* Select signed 1/sqrt(±0). MPFR rec_sqrt maps both to +inf. */
        if (mpfr_zero_p(a)) {
            mpfr_sqrt(y, a, MPFR_RNDN);
            mpfr_ui_div(y, 1, y, MPFR_RNDN);
            printf("%08" PRIx32 " ", bits(y));
        } else {
            INTERVAL(mpfr_rec_sqrt, a);
        }
        mpfr_add(y, a, b, MPFR_RNDN);
        printf("%08" PRIx32 " ", bits(y));
        mpfr_sub(y, a, b, MPFR_RNDN);
        printf("%08" PRIx32 " ", bits(y));
        mpfr_mul(y, a, b, MPFR_RNDN);
        printf("%08" PRIx32 " ", bits(y));
        mpfr_fma(y, a, b, c, MPFR_RNDN);
        printf("%08" PRIx32 "\n", bits(y));
    }
    mpfr_clears(a, b, c, y, z, (mpfr_ptr)0);
    return n != EOF || ferror(stdin) || fflush(stdout) || ferror(stdout);
}
