// defect: u = u + 1 => u = u + 0
// defect: u = u - 1 => u = u - 0
// defect: (u & 0xfffffff) == 0 => (u & 0xfffffff) == 1
// defect: double high = a < b ? b : a => double high = b
// defect: double low = a < b ? a : b => double low = b
// defect: (asif_m64_f2u(y) & 0x7fffffff) == 0x7f800000 => (asif_m64_f2u(y) & 0x7fffffff) == 0x7f800001
// defect: (u >= 0x7ff0000000000000) => ((int64_t)u >= 0x7ff0000000000000)
// defect: (u >= 0x7ff0000000000000) => (u >= 0x7ff0000000000000 && u >> 63 != 0)
/* hypotf: the root of MPFR on edges, random words, exact midpoints and sums close to one. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/hypotf.h"

static mpfr_t p, q, r;
static unsigned long long ties;

static void one(uint32_t a, uint32_t b) {
    float x = U2F(a), y = U2F(b), want;
    if (isinf(x) || isinf(y)) {
        want = INFINITY;
    } else if (isnan(x) || isnan(y)) {
        want = NAN;
    } else {
        mpfr_set_flt(p, x, MPFR_RNDN);
        mpfr_set_flt(q, y, MPFR_RNDN);
        int t = mpfr_hypot(r, p, q, MPFR_RNDZ);
        want = to_float(r, t);
        /* An exact result with 25 bits is a midpoint, unless it underflows. */
        ties += t == 0 && !mpfr_zero_p(r) && mpfr_min_prec(r) == 25;
    }
    compare32("hypotf", F2U(as_if_hypotf_cr(x, y)), F2U(want), (uint32_t[]){a, b}, 2);
}

/* Both orders and random signs. */
static void both(uint32_t a, uint32_t b) {
    uint64_t s = rng();
    a |= (uint32_t)(s & 1) << 31;
    b |= (uint32_t)(s >> 1 & 1) << 31;
    if (s & 4) one(a, b);
    else one(b, a);
}

/* A tie of the integers a and b: a*a + b*b is the square of an odd number of 25 bits. */
static int triple(uint32_t *a, uint32_t *b) {
    uint64_t s = rng();
    uint32_t m = 2 + (uint32_t)s % 5790, n = 1 + (uint32_t)(s >> 16) % (m - 1);
    if (((m ^ n) & 1) == 0) return 0;
    uint32_t c = m * m + n * n;
    if (c >= 1u << 25) return 0;
    uint32_t least = ((1u << 24) + c - 1) / c, most = ((1u << 25) - 1) / c;
    if (least > most) return 0;
    uint32_t k = (least + (uint32_t)(s >> 32) % (most - least + 1)) | 1;
    if (k > most) return 0;
    *a = k * (m * m - n * n);
    *b = k * 2 * m * n;
    return *a < 1u << 24;
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 2000000);
    mpfr_inits2(24, p, q, (mpfr_ptr)0);
    mpfr_init2(r, PRECISION);
    for (size_t i = 0; i < 2 * COUNT(EDGES32); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES32); j++)
            one(EDGES32[i / 2] | (uint32_t)(i & 1) << 31, EDGES32[j / 2] | (uint32_t)(j & 1) << 31);
    /* From docs/hypot-audit.md: the root in binary64 is a midpoint, the exact one is not. */
    for (int b = -15; b <= 15; b++)
        for (int e = -137; e <= 104; e++)
            both(F2U(ldexpf((float)(9440256 + 3 * b), e)),
                 F2U(ldexpf((float)(12584960 + 2 * b), e - 12)));
    /* A tie between the largest number and 2^128, and its neighbors: (2^25 - 1) * 2^103. */
    for (int i = -2; i <= 2; i++)
        for (int j = -2; j <= 2; j++)
            both(F2U(0x1p103f * 12091519) + (uint32_t)i, F2U(0x1p103f * 31300080) + (uint32_t)j);
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t s = rng(), t = rng();
        uint32_t a = (uint32_t)s, b = (uint32_t)(s >> 32), c = (uint32_t)(t >> 40) % 5 - 2;
        one(a, b);
        /* Exponents that differ by at most 13. */
        uint32_t near = (a & 0x7fffffff) - (uint32_t)(t & 0x06ffffff);
        both(a & 0x7fffffff, near & 0x7fffffff);
        /* x*x + y*y next to (x + u/2)^2 for the last place u of x. */
        uint32_t m = 1u << 23 | (a & 0x7fffff);
        int e = (int)(t >> 48 & 0xff) % 253 - 149;
        both(F2U(ldexpf((float)m, e)), F2U(ldexpf((float)sqrt(m + 0.25), e)) + c);
        /* The same for a smaller x. */
        uint32_t less = m - (b & 0xfff);
        double y = sqrt((m + 0.5 - less) * (m + 0.5 + less));
        both(F2U(ldexpf((float)less, e)), F2U(ldexpf((float)y, e)) + c);
        /* Exact ties, down to subnormal arguments, and their neighbors. */
        uint32_t f, g;
        if (triple(&f, &g)) {
            both(F2U(ldexpf((float)f, e)), F2U(ldexpf((float)g, e)));
            both(F2U(ldexpf((float)f, e)), F2U(ldexpf((float)g, e)) + c);
        }
        /* Subnormal arguments, and small ones. */
        both(a & 0x7fffff, b & 0x7fffff);
        both(a & 0x3ff, b & 0x3ff);
        /* The border of overflow. */
        both(0x7f000000 | (a & 0x7fffff), 0x7e000000 + (b & 0x17fffff));
    }
    mpfr_clears(p, q, r, (mpfr_ptr)0);
    if (ties < n / 100) {
        printf("hypotf: only %llu ties\n", ties);
        return 1;
    }
    return report("hypotf", n);
}
