// defect: u = u + 1 => u = u - 1
// defect: u = u - 1 => u = u + 1
// defect: (u & 1) == 0 => (u & 1) == 1
// defect base.h: (a - (s - v)) + (b - v) => (a - (s - v)) - (b - v)
// defect: asif_m64_d2u(s.hi); => asif_m64_d2u(s.hi); if (u > 0xfff0000000000000) u = 0;
// defect: asif_m64_d2u(s.hi); => asif_m64_d2u(s.hi); if (u >> 51 == 0xfff) u = 0;
/* fmaf: exact arithmetic of MPFR on edges, random words and sums close to a midpoint. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/fmaf.h"

static void one(uint32_t a, uint32_t b, uint32_t c) {
    float x = U2F(a), y = U2F(b), z = U2F(c), want;
    if (!isfinite(x) || !isfinite(y) || !isfinite(z) || (double)x * y == 0) {
        want = (float)((double)x * y + z);
    } else {
        mpfr_t p, q, r;
        mpfr_inits2(24, p, q, (mpfr_ptr)0);
        mpfr_init2(r, 700); /* Wide enough for the exact sum. */
        mpfr_set_flt(p, x, MPFR_RNDN);
        mpfr_set_flt(q, y, MPFR_RNDN);
        mpfr_mul(r, p, q, MPFR_RNDZ);
        mpfr_set_flt(p, z, MPFR_RNDN);
        if (mpfr_add(r, r, p, MPFR_RNDZ)) abort();
        /* An exact zero is +0 here, since the product is not zero. */
        want = mpfr_zero_p(r) ? 0.0f : exact_to_float(r);
        mpfr_clears(p, q, r, (mpfr_ptr)0);
    }
    compare32("fmaf", F2U(as_if_fmaf_cr(x, y, z)), F2U(want), (uint32_t[]){a, b, c}, 3);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 2000000);
    for (size_t i = 0; i < 2 * COUNT(EDGES32); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES32); j++)
            for (size_t k = 0; k < 2 * COUNT(EDGES32); k++)
                one(EDGES32[i / 2] | (uint32_t)(i & 1) << 31, EDGES32[j / 2] | (uint32_t)(j & 1) << 31,
                    EDGES32[k / 2] | (uint32_t)(k & 1) << 31);
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t r = rng();
        uint32_t a = (uint32_t)r, b = (uint32_t)(r >> 32), c = (uint32_t)rng();
        one(a, b, c);
        /* A product with few bits puts x*y + z next to a midpoint for a tiny y or z. */
        uint32_t s = (uint32_t)rng();
        a = 0x3f800000 | (a & 0x007ff000);
        b = 0x3f800000 | (b & 0x007ff000);
        one(a, b, 0x2e000000 + (s & 0x83ffffff));
        one(a, 0x33000000 | (s & 0x81800001), c & 0xc07fffff);
        one(a & 0xffff0000, b, (c & 0x80000003) | (0x007ffff0 & s));
    }
    return report("fmaf", n);
}
