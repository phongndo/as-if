// defect: ay == 0 || ux == 0x3ff0000000000000 => ay == 0
// defect: 2 - (uint32_t)(m >> s & 1) => 2 - (uint32_t)(m & 1)
// defect: (m & ((1ull << s) - 1)) != 0 => (m & ((1ull << s) - 2)) != 0
// defect: e > 1075 => e > 1076
// defect: p == 1 ? ux & 0x8000000000000000 => p != 0 ? ux & 0x8000000000000000
// defect: ax == 0x3ff0000000000000 && p != 0 => ax == 0x3ff0000000000000 && p == 1
// defect: (ax > 0x3ff0000000000000 ? 1 : 0) ^ (uy >> 63) => (ax > 0x3ff0000000000000 ? 1 : 0)
// defect: ux != ax && p == 0 => ux != ax && p == 0 && ay < 0x3ff0000000000000
// defect: ay < 0x3bf0000000000000 => ay < 0x3cb0000000000000
// defect: t.hi > 709.8 => t.hi > 709.0
// defect: t.hi < -745.2 => t.hi < -745.0
// defect: if (g.sure != 0) return => return
// defect: return asif_m64_u2d(sign | w) => return asif_m64_u2d(w)
// defect pow_core.h: asif_m64_dd_near(p, 66) => asif_m64_dd_near(p, 80)
// defect pow_core.h: d.lo + (a.v - p.lo * 0.5) => a.v - p.lo * 0.5
// undefined [shift exponent]: e > 1075 => e > 1200
// modes [passing zero to __builtin_clz()]: asif_m64_normalize(ax) => asif_m64_normalize(asif_m64_d2u(asif_m64_u2d(ax) + x * 0.0))
/* pow against MPFR, which has the special values of C: all pairs of edges, random words, powers
 * next to a midpoint, the borders of overflow and underflow, exact powers and ties. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/pow.h"

static mpfr_t bx, by, bv;
static unsigned long long ties, slow, main_path;

static void one(uint64_t x, uint64_t y) {
    mpfr_set_d(bx, U2D(x), MPFR_RNDN);
    mpfr_set_d(by, U2D(y), MPFR_RNDN);
    int inexact = mpfr_pow(bv, bx, by, MPFR_RNDZ);
    ties += !inexact && mpfr_regular_p(bv) && mpfr_min_prec(bv) == 54;
    uint64_t got = D2U(as_if_pow_cr(U2D(x), U2D(y)));
    compare64("pow", got, D2U(to_double(bv, inexact)), (uint64_t[]){x, y}, 2);
}

/* Random signs. */
static void any(double x, double y) {
    uint64_t s = rng();
    one(D2U(x) ^ (s & 1) << 63, D2U(y) ^ (s >> 1 & 1) << 63);
}

/* x and its neighbors. */
static void around(double x, double y) {
    for (int i = -1; i <= 1; i++) one(D2U(x) + (uint64_t)i, D2U(y));
}

/* x = z^(1/y) for a number z in bv. */
static double root(double y) {
    mpfr_log(bv, bv, MPFR_RNDN);
    mpfr_div_d(bv, bv, y, MPFR_RNDN);
    mpfr_exp(bv, bv, MPFR_RNDN);
    return mpfr_get_d(bv, MPFR_RNDN);
}

/* The midpoint after the code c. */
static void midpoint(uint64_t c) {
    mpfr_set_d(bv, U2D(c), MPFR_RNDN);
    if (c + 1 == 0x7ff0000000000000) mpfr_set_ui_2exp(by, 1, 1024, MPFR_RNDN);
    else mpfr_set_d(by, U2D(c + 1), MPFR_RNDN);
    mpfr_add(bv, bv, by, MPFR_RNDN);
    mpfr_div_2ui(bv, bv, 1, MPFR_RNDN);
}

/* x = g^(2^r) * 2^b and y = n / 2^r, whose power has few bits. */
static void few_bits(void) {
    for (int r = 0; r < 8; r++)
        for (uint64_t g = 1; g < 1ull << 53; g += g < 5000 ? 2 : 2 * (rng() % (g / 8))) {
            unsigned __int128 a = g, p = 1;
            for (int i = 0; i < r && a < 1ull << 53; i++) a = a * a;
            if (a >= 1ull << 53) break;
            for (int n = 1; n < 1100; n++) {
                if (g > 1) p *= g;
                if (p >= 1ull << 55) break;
                if (r > 0 && n % 2 == 0) continue;
                for (int i = 0; i < (g > 40 ? 4 : 40); i++) {
                    int b = (int)(rng() % 2098) - 1074;
                    if (rng() % 8) b = b / n / (1 << r) * (1 << r);
                    any(ldexp((double)(uint64_t)a, b), ldexp((double)n, -r));
                }
            }
        }
}

/* How often the fast path has two neighbors left. */
static void count(uint64_t x, double y) {
    if (x == 0 || x >= 0x7ff0000000000000 || x == 0x3ff0000000000000) return;
    if (!(fabs(y) >= 0x1p-40 && fabs(y) < 0x1p64)) return;
    asif_m64_dd t = asif_m64_dd_mul_d(asif_m64_pow_ln(asif_m64_normalize(x)), y);
    if (!(t.hi < 709 && t.hi > -708 && fabs(t.hi) > 0x1p-20)) return;
    main_path++;
    slow += asif_m64_pow_exp(t).sure == 0;
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    mpfr_inits2(PRECISION, bx, by, bv, (mpfr_ptr)0);
    for (size_t i = 0; i < 2 * COUNT(EDGES64); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES64); j++)
            one(EDGES64[i / 2] | (uint64_t)(i & 1) << 63, EDGES64[j / 2] | (uint64_t)(j & 1) << 63);
    /* Every small half of an integer as y. */
    for (size_t i = 0; i < 2 * COUNT(EDGES64); i++)
        for (int j = -2200; j <= 2200; j++)
            one(EDGES64[i / 2] | (uint64_t)(i & 1) << 63, D2U((double)j / 2));
    /* Integers and halves next to the largest number with a fraction. */
    for (int i = -40; i <= 40; i++)
        for (int k = 50; k <= 54; k++) {
            uint64_t y = D2U(ldexp(1.0, k)) + (uint64_t)i;
            one(0xbff0000000000000, y);
            one(0xbff0000000000001, y);
            one(0xbfefffffffffffff, y | 1ull << 63);
        }
    few_bits();
    static const uint64_t borders[] = {0x7fefffffffffffff, 0x7feffffffffffffe, 0x000fffffffffffff,
                                       0x0010000000000000, 0, 1, 2, 0x3fefffffffffffff};
    for (unsigned long long i = 0; i < n && wrong < 1000; i++) {
        uint64_t s = rng();
        one(rng(), rng());
        /* A power in the range of binary64, from any x and from one near 1. */
        uint64_t x = rng() % 0x7ff0000000000000;
        if (s & 1) x = 0x3ff0000000000000 + (rng() >> 12 >> s % 52) - (rng() >> 12 >> s % 52);
        if (x == 0 || x == 0x3ff0000000000000) continue;
        double l = log(U2D(x));
        double v = ((double)(s >> 11) * 0x1p-53 * 2104 - 1078) * 0.6931471805599453;
        double y = v / l;
        any(U2D(x), y);
        any(U2D(x), rint(y));
        count(x, y);
        /* A power near 1. */
        any(U2D(x), ldexp(y, -(int)(rng() % 80)));
        /* Next to a midpoint, and next to a border. */
        midpoint(rng() % 0x7ff0000000000000);
        around(root(y), y);
        midpoint(borders[s >> 61]);
        around(root(y), y);
        midpoint(borders[s >> 61]);
        mpfr_log(bv, bv, MPFR_RNDN);
        mpfr_set_d(bx, U2D(x), MPFR_RNDN);
        mpfr_log(bx, bx, MPFR_RNDN);
        mpfr_div(bv, bv, bx, MPFR_RNDN);
        around(U2D(x), mpfr_get_d(bv, MPFR_RNDN));
        /* The midpoints on both sides of 1. */
        midpoint(0x3fefffffffffffff + (s >> 60 & 1));
        around(root(y), y);
    }
    mpfr_clears(bx, by, bv, (mpfr_ptr)0);
    printf("pow: %llu ties, the slow path for %llu of %llu\n", ties, slow, main_path);
    return report("pow", wrong || ties < 500 ? 0 : n);
}
