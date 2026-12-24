// defect: 0x1.5555555555555p-56 => 0.0
// defect: fma(r, p.lo, c.lo) => c.lo
// defect: (s.lo + t.lo) => (s.lo - t.lo)
// defect: (d.lo + (a.v - p.lo * 0.5)) => (a.v - p.lo * 0.5)
// defect: 0x1.745d1745d1746p-4 => 0.0
// defect: 0x1.999999999999ap-3 => 0x1.99999999ap-3
// defect: fma(k, -0x1.cf79abc9e3b3ap-47, t.lo) => k * -0x1.cf79abc9e3b3ap-47
// defect: e < -1021 => e < -1023
// defect: c >= 0x7ff0000000000000 => c > 0x7fffffffffffffff
// defect: dd_code(p, e, 66) => dd_code(p, e, 90)
// undefined [outside the range of representable values of type 'int']: (int)k => (int)(k * 0x1p20)
// undefined [out of bounds for type 'const double[128][2]']: (uint32_t)n & 127 => (uint32_t)n & 255
/* Both halves of the fast path of pow against MPFR: the relative error of the logarithm, and the
 * exponential of two words, which has to be the rounding or the neighbors on both sides. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/pow_core.h"

static mpfr_t a, b, v, e;
static double worst;
static unsigned long long unsure, normal, normal_unsure;

/* The error of ln(x) in units of 2^-76 of it. */
static void logarithm(uint64_t u) {
    if (u == 0x3ff0000000000000) return;
    note("pow_ln", &u, 1);
    asif_m64_dd l = asif_m64_pow_ln(asif_m64_normalize(u));
    mpfr_set_d(v, U2D(u), MPFR_RNDN);
    mpfr_log(v, v, MPFR_RNDN);
    mpfr_set_d(a, l.hi, MPFR_RNDN);
    mpfr_add_d(a, a, l.lo, MPFR_RNDN);
    mpfr_sub(e, a, v, MPFR_RNDN);
    mpfr_div(e, e, v, MPFR_RNDN);
    mpfr_mul_2ui(e, e, 76, MPFR_RNDN);
    double r = fabs(mpfr_get_d(e, MPFR_RNDN));
    if (r > worst) worst = r;
    (compare64)("pow_ln", r <= 1.125 && fabs(l.lo) <= 0x1p-53 * fabs(l.hi + l.lo), 1, &u, 1);
}

/* t = hi + lo. */
static void exponential(double hi, double lo) {
    if (!(hi >= -745.2 && hi <= 709.8)) return;
    uint64_t in[] = {D2U(hi), D2U(lo)};
    note("pow_exp", in, 2);
    asif_m64_guess g = asif_m64_pow_exp((asif_m64_dd){hi, lo});
    mpfr_set_d(a, hi, MPFR_RNDN);
    mpfr_add_d(a, a, lo, MPFR_RNDN);
    int t = mpfr_exp(v, a, MPFR_RNDZ);
    if (g.sure) {
        (compare64)("pow_exp", g.c, D2U(to_double(v, t)), in, 2);
        return;
    }
    if (hi > -700) unsure++;
    /* c < e^t < c + 1, where the code of infinity is 2^1024. */
    int below = mpfr_cmp_d(v, U2D(g.c)) >= 0;
    int above = g.c + 1 == 0x7ff0000000000000 ? mpfr_cmp_ui_2exp(v, 1, 1024) < 0
                                              : mpfr_cmp_d(v, U2D(g.c + 1)) < 0;
    (compare64)("pow_exp", below && above, 1, in, 2);
}

/* A second word for the first one. */
static double low(double hi) {
    return hi * (0x1p-53 * ((double)(int64_t)rng() * 0x1p-63));
}

/* t next to the logarithm of the midpoint after the code c, at the distance 2^-away. */
static void midpoint(uint64_t c, int away) {
    if (c >= 0x7ff0000000000000) return;
    mpfr_set_d(a, U2D(c), MPFR_RNDN);
    if (c + 1 == 0x7ff0000000000000) mpfr_set_ui_2exp(b, 1, 1024, MPFR_RNDN);
    else mpfr_set_d(b, U2D(c + 1), MPFR_RNDN);
    mpfr_add(a, a, b, MPFR_RNDN);
    mpfr_div_2ui(a, a, 1, MPFR_RNDN);
    mpfr_log(a, a, MPFR_RNDN);
    double hi = mpfr_get_d(a, MPFR_RNDN);
    mpfr_sub_d(a, a, hi, MPFR_RNDN);
    double lo = mpfr_get_d(a, MPFR_RNDN);
    double d = ldexp(1.0 + 0x1p-52 * (double)(rng() >> 12), -away);
    if (fabs(lo) + d > 0x1p-50 * fabs(hi)) return;
    exponential(hi, lo + d);
    exponential(hi, lo - d);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 400000);
    mpfr_inits2(400, a, b, v, e, (mpfr_ptr)0);
    for (size_t i = 0; i < COUNT(EDGES64); i++)
        for (int j = -3; j <= 3; j++) {
            uint64_t u = EDGES64[i] + (uint64_t)j;
            if (u - 1 < 0x7fefffffffffffff) logarithm(u);
        }
    static const double borders[] = {709.8, 0x1.62e42fefa39efp+9, 0x1.62e42fefa39f0p+9, -708.4,
                                     -0x1.6232bdd7abcd2p+9, -0x1.74385446d71c3p+9,
                                     -0x1.74910d52d3051p+9, -745.2, 0.0};
    for (size_t i = 0; i < COUNT(borders); i++)
        for (int j = -300; j <= 300; j++) {
            double hi = borders[i] == 0 ? j * 0x1p-60 : U2D(D2U(borders[i]) + (uint64_t)j);
            exponential(hi, 0.0);
            exponential(hi, low(hi));
        }
    for (int j = 1; j < 200; j++) midpoint(0x7ff0000000000000 - (uint64_t)j, 54 + j % 20);
    for (unsigned long long i = 0; i < n && wrong < 1000; i++) {
        uint64_t s = rng();
        logarithm(1 + s % 0x7fefffffffffffff);
        /* Next to 1, at every distance. */
        logarithm(0x3ff0000000000000 + (rng() >> 12 >> s % 52));
        logarithm(0x3ff0000000000000 - (rng() >> 12 >> s % 52));
        /* Next to a row of the table: x = 1/c has a large r at its ends. */
        logarithm(0x3fe0000000000000 + ((s & 255) << 45) + (s >> 8 & 0xffff) - 0x8000);
        double t = (double)(rng() >> 11) * 0x1p-53 * 1455 - 745.2;
        unsigned long long before = unsure;
        exponential(t, low(t));
        normal += t > -700;
        normal_unsure += unsure - before;
        t = ldexp(t, -(int)(s % 70));
        exponential(t, low(t));
        midpoint(rng() % 0x7ff0000000000000, 54 + (int)(s >> 40 & 31));
        midpoint(rng() >> 12 >> s % 52, 54 + (int)(s >> 40 & 31));
    }
    mpfr_clears(a, b, v, e, (mpfr_ptr)0);
    printf("pow_core: the largest error of a logarithm is %.4f * 2^-76\n", worst);
    printf("pow_core: %llu of %llu random exponentials have both neighbors\n", normal_unsure,
           normal);
    return report("pow_core", wrong ? 0 : 8 * n);
}
