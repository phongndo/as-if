// defect: ? q : q | 1 => ? q : q
// defect: if (s > 126) return 1; => if (s > 126) return 0;
// defect: {m - a.m, a.e, b.s} => {m - a.m, a.e, a.s}
// defect: s = 1250 - e => s = 1249 - e
// defect: if (s > 127) return 0; => if (s > 126) return 0;
// defect: (q & 1) != 0 => (q & 1) == 0
// defect: c < 0x7ff0000000000000 ? c => c < 0x7ff8000000000000 ? c
// defect: return x + z; => return x * y + z;
// defect: if (r.m == 0) return 0.0; => if (r.m == 0) return asif_m64_u2d(r.s);
// defect: w.e + 1126 => w.e + 1125
// defect: __builtin_clzll((uint64_t)m) + 64 => __builtin_clzll((uint64_t)m) + 63
// defect wide.h: 52 - s => 51 - s
// undefined [shift exponent]: if (s > 126) return 1; => ;
// undefined [shift exponent]: if (s > 127) return 0; => ;
// undefined [passing zero to __builtin_clz()]: if (r.m == 0) return 0.0; => ;
/* fma: MPFR and the fused instruction on edges, random words, cancellation, sums at and next to a
 * midpoint, subnormal results and the border of overflow. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/fma.h"

static mpfr_t p, q, r, s;
static unsigned long long ties, tiny, zeros;

static void one(uint64_t a, uint64_t b, uint64_t c) {
    double x = U2D(a), y = U2D(b), z = U2D(c), want;
    if (!isfinite(x) || !isfinite(y) || !isfinite(z) || x == 0 || y == 0) {
        /* Without an overflow of x*y next to an infinite z. */
        want = isfinite(x) && isfinite(y) ? 0 * x * y + z : x * y + z;
    } else {
        mpfr_set_d(p, x, MPFR_RNDN);
        mpfr_set_d(q, y, MPFR_RNDN);
        mpfr_set_d(s, z, MPFR_RNDN);
        int t = mpfr_fma(r, p, q, s, MPFR_RNDZ);
        /* An exact zero is +0 here, since the product is not zero. */
        want = mpfr_zero_p(r) ? 0.0 : to_double(r, t);
        ties += t == 0 && !mpfr_zero_p(r) && mpfr_min_prec(r) == 54;
        tiny += fabs(want) < 0x1p-1022 && mpfr_min_prec(r) > 53;
        zeros += mpfr_zero_p(r) != 0;
    }
    compare64("fma", D2U(as_if_fma_cr(x, y, z)), D2U(want), (uint64_t[]){a, b, c}, 3);
    compare64("the instruction", D2U(fma(x, y, z)), D2U(want), (uint64_t[]){a, b, c}, 3);
}

/* z and the words around it, with both signs. */
static void around(double x, double y, double z) {
    for (int d = -1; d <= 1; d++) {
        one(D2U(x), D2U(y), D2U(z) + (uint64_t)d);
        one(D2U(-x), D2U(y), D2U(z) + (uint64_t)d);
    }
}

/* An edge with both signs. */
static uint64_t edge(size_t i) { return EDGES64[i / 2] | (uint64_t)(i & 1) << 63; }

/* A number from 2^e up to 2^(e+1). */
static double from(uint64_t bits, int e) { return ldexp(1 + (double)(bits >> 12) * 0x1p-52, e); }

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 1000000);
    const uint64_t top = 1ull << 63, keep = 0x800fffffffffffff;
    mpfr_inits2(53, p, q, s, (mpfr_ptr)0);
    mpfr_init2(r, PRECISION);
    for (size_t i = 0; i < 2 * COUNT(EDGES64); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES64); j++)
            for (size_t k = 0; k < 2 * COUNT(EDGES64); k++)
                one(edge(i), edge(j), edge(k));
    /* Every distance between the exponents of x*y and z, down to subnormal results. */
    for (int d = -140; d <= 140; d++)
        for (int k = 0; k < 400; k++) {
            uint64_t a = rng() & keep, b = rng() & keep, c = rng() & keep, t = rng();
            uint64_t e = k % 4 ? 300 + t % 1400 : 1 + t % 160, f = 1 + (t >> 20) % 2046;
            long g = (long)e + 1023 - (long)f, h = (long)e + d;
            if (g < 0 || g > 2046 || h < 0 || h > 2046) continue;
            one(a | f << 52, b | (uint64_t)g << 52, c | (uint64_t)h << 52);
        }
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t a = rng(), b = rng(), c = rng(), t = rng();
        one(a, b, c);
        int e = (int)(t & 0x7ff) % 900 - 450, f = (int)(t >> 11 & 0x7ff) % 900 - 450;
        double x = from(a, e), y = from(b, f), z = from(c, e);
        /* Cancellation of all bits but those of the error of the product, and of all bits. */
        double h = x * y, l = fma(x, y, -h);
        around(x, y, h);
        one(D2U(ldexp((double)(a >> 40), e)), D2U(ldexp((double)(b >> 40), f)),
            D2U(-ldexp((double)((a >> 40) * (b >> 40)), e + f)));
        /* x*y + z at a midpoint next to h, and next to it. */
        double u = ldexp(1, ilogb(h) - 53);
        around(x, y, (t >> 40 & 1 ? u : -u) - l);
        /* A product of half a unit in the last place of z, and nearly so. */
        around(ldexp(1, f), ldexp(1, e - f - 53), z);
        one(D2U(ldexp(1, f)) + (t >> 41 & 3), D2U(ldexp(1, e - f - 53)) - (t >> 43 & 1),
            D2U(z) | (t & top));
        one(D2U(z), D2U(ldexp(1, f)), D2U(ldexp(1, e + f - 53)) + (t >> 41 & 3));
        /* Subnormal results: random ones, products of few bits, and two numbers of a size. */
        int k = (int)(t >> 44) % 120;
        one(D2U(ldexp(x, -e)) | (t & top), D2U(ldexp(y, -f - 1074 + k % 56)),
            c & 0x801fffffffffffff & ~0ull << (k % 53));
        one(D2U(ldexp((double)(a >> 40 | 1), -500 - k)),
            D2U(ldexp((double)(b >> 40 | 1), k - 577 + k % 4)), c & 0x801fffffffffffff);
        one(D2U(ldexp(x, -e - 60)), D2U(ldexp(y, -f - 1074 + k)),
            D2U(ldexp(y, -f - 1074 + k)) ^ (t & top));
        /* The border of overflow. */
        one(D2U(ldexp(x, 500 - e)), D2U(ldexp(y, 523 - f)),
            (c & keep) | (uint64_t)(2046 - k % 3) << 52);
        around(ldexp(1, 500), ldexp(1 - (double)(k % 3) * 0x1p-53, 470), 0x1.fffffffffffffp1023);
    }
    mpfr_clears(p, q, r, s, (mpfr_ptr)0);
    if (ties < n || tiny < n || zeros < n / 2) {
        printf("fma: %llu ties, %llu rounded subnormal results, %llu zeros\n", ties, tiny, zeros);
        return 1;
    }
    return report("fma", n);
}
