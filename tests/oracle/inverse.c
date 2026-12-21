/* Verify inverse-function corrections without calling any inverse. For a
 * strictly monotone forward map, separate the input from the images of both
 * cell midpoints. Accept only strict separation, including for even codes. */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static double real32(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof f);
    return f;
}

enum Op { ERF, ERFC, CDF };

/* Outward bound on F(y) at an exact boundary. CDF(y) =
 * erfc((-y)/sqrt(2))/2. erfc decreases. The sign of -y determines
 * which bound on the positive denominator gives the desired quotient. */
static void forward(mpfr_t v, enum Op op, const mpfr_t y, mpfr_rnd_t r) {
    if (op == ERF) mpfr_erf(v, y, r);
    if (op == ERFC) mpfr_erfc(v, y, r);
    if (op == CDF) {
        mpfr_t d;
        mpfr_init2(d, mpfr_get_prec(v));
        mpfr_rnd_t z = r == MPFR_RNDU ? MPFR_RNDD : MPFR_RNDU;
        mpfr_sqrt_ui(d, 2, mpfr_sgn(y) < 0 ? r : z);
        mpfr_neg(v, y, MPFR_RNDN);
        mpfr_div(v, v, d, z);
        mpfr_erfc(v, v, r);
        mpfr_div_2ui(v, v, 1, r);
        mpfr_clear(d);
    }
}

static int separated(enum Op op, double x, const mpfr_t y, int want_below) {
    mpfr_t v;
    mpfr_init2(v, mpfr_get_prec(y));
    forward(v, op, y, want_below ? MPFR_RNDU : MPFR_RNDD);
    int cmp = mpfr_cmp_d(v, x);
    int ok = mpfr_number_p(v) && (want_below ? cmp < 0 : cmp > 0);
    mpfr_clear(v);
    return ok;
}

static int cell(enum Op op, uint32_t u, uint32_t w) {
    double y = real32(w), x = real32(u);
    if (!isfinite(y) || !isfinite(x) || !(fabs(y) >= 0x1p-126)) return 0;
    uint32_t step = y > 0 ? 1 : UINT32_MAX;
    /* Adjacent normal outputs and their midpoints are exact in binary64. */
    double lo = (y + real32(w-step))/2, hi = (y + real32(w+step))/2;
    if (!(lo < y && y < hi) || !isfinite(lo) || !isfinite(hi)) return 0;
    mpfr_t m;
    mpfr_init2(m, 160);
    mpfr_set_d(m, lo, MPFR_RNDN);
    int pass = separated(op, x, m, op != ERFC);
    mpfr_set_d(m, hi, MPFR_RNDN);
    pass &= separated(op, x, m, op == ERFC);
    mpfr_clear(m);
    return pass;
}

int main(void) {
    unsigned counts[3] = {0};
    char name[24];
    unsigned x, w;
    while (scanf("%23s", name) == 1) {
        if (scanf("%x%x", &x, &w) != 2) return 1;
        enum Op op;
        if (!strcmp(name, "erfinvf")) op = ERF;
        else if (!strcmp(name, "erfcinvf")) op = ERFC;
        else if (!strcmp(name, "normcdfinvf")) op = CDF;
        else return 1;
        if (!cell(op, x, w) || cell(op, x, w+1) || cell(op, x, w-1)) {
            fprintf(stderr, "failed %s %08x %08x\n", name, x, w);
            return 1;
        }
        ++counts[op];
    }
    if (ferror(stdin) || !counts[0] || !counts[1] || !counts[2]) return 1;
    printf("forward MPFR midpoint checks and neighbor rejections: erf=%u erfc=%u CDF=%u\n",
           counts[0], counts[1], counts[2]);
    /* m is the lower binary32 midpoint. m + 2^-52 is halfway from m
     * to the next binary64. Strict bounds settle both rounding questions. */
    const double z = real32(0x34247c90);
    double mid = (real32(0x406d873e) + real32(0x406d873f))/2;
    mpfr_t m;
    mpfr_init2(m, 160);
    mpfr_set_d(m, mid, MPFR_RNDN);
    int ok = separated(ERFC, z, m, 0);
    ok &= mpfr_get_flt(m, MPFR_RNDN) == real32(0x406d873e);
    ok &= mpfr_add_d(m, m, 0x1p-52, MPFR_RNDN) == 0;
    ok &= separated(ERFC, z, m, 1);
    mpfr_clear(m);
    if (!ok || !cell(ERFC, 0x34247c90, 0x406d873f)) return 1;
    printf("erfcinvf 34247c90 direct=406d873f rn64=%a via64=406d873e\n", mid);
    return 0;
}
