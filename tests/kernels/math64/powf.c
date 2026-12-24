// defect: ay == 0 || ux == 0x3f800000 => ay == 0
// defect: 2 - (m >> s & 1) => 2 - (m & 1)
// defect: (m & ((1u << s) - 1)) != 0 => (m & ((1u << s) - 2)) != 0
// defect: p == 1 ? ux & 0x80000000 => p != 0 ? ux & 0x80000000
// defect: ax == 0x3f800000 && p != 0 => ax == 0x3f800000 && p == 1
// defect: (ax > 0x3f800000 ? 1 : 0) ^ (uy >> 31) => (ax > 0x3f800000 ? 1 : 0)
// defect: ux != ax && p == 0 => ux != ax && p == 0 && ay < 0x3f800000
// defect: t > 89.0 => t > 88.5
// defect: t < -104.0 => t < -103.5
// defect: rint(t * 0x1.71547652b82fep+7) => rint(t * 0x1.6p+7)
// defect: (n >> 7) + 1023 => n / 128 + 1023
// defect: double t = (double)y * l.hi => double t = (float)((double)y * l.hi)
// defect: if (c == h) => if (c == h || t != 0.0)
// defect: return asif_m64_u2f(sign | w) => return asif_m64_u2f(w)
// undefined [passing zero to __builtin_clz()]: if (ay == 0 || ux == 0x3f800000) return 1.0f; => if (ay == 0 || ux == 0x3f800000) return 1.0f; if (ax == 0) (void)asif_m64_ln(asif_m64_normalize(asif_m64_widen32(ax)));
// modes [passing zero to __builtin_clz()]: asif_m64_widen32(ax) => asif_m64_d2u((double)asif_m64_u2f(ax))
/* powf against MPFR, which has the special values of C: all pairs of edges, random words, powers
 * next to a midpoint, the borders of overflow and underflow, exact powers and ties. A search looks
 * for the pairs with a power very close to a midpoint. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/powf.h"

static mpfr_t bx, by, bv;
static unsigned long long ties, close_ones;

static void one(uint32_t x, uint32_t y) {
    mpfr_set_flt(bx, U2F(x), MPFR_RNDN);
    mpfr_set_flt(by, U2F(y), MPFR_RNDN);
    int inexact = mpfr_pow(bv, bx, by, MPFR_RNDZ);
    ties += !inexact && mpfr_regular_p(bv) && mpfr_min_prec(bv) == 25;
    uint32_t got = F2U(as_if_powf_cr(U2F(x), U2F(y)));
    compare32("powf", got, F2U(to_float(bv, inexact)), (uint32_t[]){x, y}, 2);
}

/* Random signs. */
static void any(float x, float y) {
    uint64_t s = rng();
    one(F2U(x) ^ (uint32_t)(s & 1) << 31, F2U(y) ^ (uint32_t)(s >> 1 & 1) << 31);
}

/* x and its neighbors. */
static void around(float x, float y) {
    for (int i = -1; i <= 1; i++) one(F2U(x) + (uint32_t)i, F2U(y));
}

/* x = a * 2^b and y = n / 2^r, whose power has few bits if a is a power with the exponent 2^r. */
static void few_bits(void) {
    for (int r = 0; r < 8; r++)
        for (uint64_t g = 1; g < 1u << 24; g += g < 5000 ? 2 : 2 * (rng() % 1024)) {
            uint64_t a = g, p = 1;
            for (int i = 0; i < r && a < 1u << 24; i++) a = a * a;
            if (a >= 1u << 24) break;
            for (int n = 1; n < 200; n++) {
                if (g > 1) p *= g;
                if (p >= 1u << 26) break;
                if (r > 0 && n % 2 == 0) continue;
                for (int i = 0; i < (g > 40 ? 4 : 40); i++) {
                    int b = (int)(rng() % 277) - 149;
                    if (rng() % 8) b = b / (1 << r) * (1 << r);
                    any(ldexpf((float)a, b), ldexpf((float)n, -r));
                }
            }
        }
}

/* Whether the power is within 2^-36 of a midpoint, as far as binary64 can tell. */
static int close_to_midpoint(float x, float y) {
    double t = (double)y * asif_m64_ln(asif_m64_normalize(D2U((double)x))).hi;
    if (!(t < 88.8 && t > -104.0)) return 0;
    double d = asif_m64_exp_near(t);
    return (float)(d * (1 - 0x1p-36)) != (float)(d * (1 + 0x1p-36));
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    mpfr_inits2(PRECISION, bx, by, bv, (mpfr_ptr)0);
    one(0x0029ab40, 0x4224ecd6); /* A subnormal x, which some processors take for 0. */
    for (size_t i = 0; i < 2 * COUNT(EDGES32); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES32); j++)
            one(EDGES32[i / 2] | (uint32_t)(i & 1) << 31, EDGES32[j / 2] | (uint32_t)(j & 1) << 31);
    /* Every small half of an integer as y. */
    for (size_t i = 0; i < 2 * COUNT(EDGES32); i++)
        for (int j = -400; j <= 400; j++)
            one(EDGES32[i / 2] | (uint32_t)(i & 1) << 31, F2U((float)j / 2));
    few_bits();
    static const double borders[] = {0x1p128, 0x1.ffffffp127, 0x1.fffffep127, 0x1p-126, 0x1.8p-149,
                                     0x1p-149, 0x1p-150, 0x1.8p-150};
    for (unsigned long long i = 0; i < n && wrong < 1000; i++) {
        uint64_t s = rng();
        one((uint32_t)s, (uint32_t)(s >> 32));
        /* A power in the range of binary32, from any x and from one near 1. */
        uint32_t x = (uint32_t)(rng() % 0x7f800000);
        if (s & 1) x = 0x3f800000 + (uint32_t)(s >> 8 & 0xffff) - 0x8000;
        if (x == 0 || x == 0x3f800000) continue;
        double l = log((double)U2F(x));
        double v = ((double)(s >> 11 & 0xffffff) * 0x1p-24 * 280 - 151) * 0.6931471805599453;
        float y = (float)(v / l);
        any(U2F(x), y);
        any(U2F(x), rintf(y));
        /* Next to a midpoint, and next to a border. */
        uint32_t c = (uint32_t)(rng() % 0x7f7fffff);
        double z = ((double)U2F(c) + (double)U2F(c + 1)) / 2;
        around((float)exp(log(z) / (double)y), y);
        double e = log(borders[s >> 61]);
        around((float)exp(e / (double)y), y);
        one(x, F2U((float)(e / l)));
        /* A search with x next to a power of two and y of any size. */
        for (int j = 0; j < 64; j++) {
            uint64_t t = rng();
            float a = U2F(0x3f800000 + (uint32_t)(t & 0x1ffffff) - 0xffffff);
            float b = (float)((double)((int64_t)t >> 32) * 0x1p-31 * 104 / log((double)a));
            if (a == 1 || !close_to_midpoint(a, b)) continue;
            close_ones++;
            one(F2U(a), F2U(b));
        }
    }
    mpfr_clears(bx, by, bv, (mpfr_ptr)0);
    printf("powf: %llu ties, %llu powers close to a midpoint\n", ties, close_ones);
    return report("powf", wrong || ties < 1000 ? 0 : n);
}
