// defect: m, 40, n) => m, 39, n)
// defect: k % 40, n) => k % 32, n)
// defect: b <= 0x7f800000 => b < 0x7f800000
// defect: a < b && => a <= b &&
// defect: i = i - 1 => i = i - 0
// defect: j + 874 => j + 873
// defect: & 0x80000000 => & 0x00000000
// undefined [division by zero]:  || b == 0) => )
/* fmodf: the exact remainder of MPFR on edges, random words, multiples and their neighbors. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/fmodf.h"

static mpfr_t p, q, r;

static void one(uint32_t a, uint32_t b) {
    float x = U2F(a), y = U2F(b), want;
    if (!isfinite(x) || isnan(y) || y == 0) {
        want = NAN;
    } else if (isinf(y)) {
        want = x;
    } else {
        mpfr_set_flt(p, x, MPFR_RNDN);
        mpfr_set_flt(q, y, MPFR_RNDN);
        if (mpfr_fmod(r, p, q, MPFR_RNDZ)) abort(); /* The remainder has at most 24 bits. */
        want = copysignf(mpfr_zero_p(r) ? 0.0f : exact_to_float(r), x);
    }
    compare32("fmodf", F2U(as_if_fmodf_cr(x, y)), F2U(want), (uint32_t[]){a, b}, 2);
}

/* m * 2^e as a word, for a float. */
static uint32_t word(uint32_t m, int e) { return F2U(ldexpf((float)m, e)); }

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 4000000);
    mpfr_inits2(24, p, q, r, (mpfr_ptr)0);
    for (size_t i = 0; i < 2 * COUNT(EDGES32); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES32); j++)
            one(EDGES32[i / 2] | (uint32_t)(i & 1) << 31, EDGES32[j / 2] | (uint32_t)(j & 1) << 31);
    /* Every pair of exponents, so every number of steps, with both signs of x. */
    for (uint32_t i = 0; i < 255; i++)
        for (uint32_t j = 0; j < 255; j++) {
            uint64_t s = rng();
            one((uint32_t)(s & 0x807fffff) | i << 23, (uint32_t)(s >> 32 & 0x807fffff) | j << 23);
        }
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t s = rng(), t = rng();
        uint32_t a = (uint32_t)s, b = (uint32_t)(s >> 32), sign = (uint32_t)t & 0x80000000;
        one(a, b);
        /* Quotients below 2^12. */
        uint32_t near = (b & 0x7fffffff) + ((uint32_t)t & 0x05ffffff);
        one(near | sign, b);
        /* A multiple of y, and its neighbors. Both factors have few bits. */
        int bits = 1 + (int)((t >> 32) % 23), e = (int)(t >> 40) % 240 - 149;
        uint32_t f = 1 + (a >> 8) % (1u << bits), g = 1 + (b >> 8) % (1u << (24 - bits));
        uint32_t x = word(f * g, e), y = word(f, e), c = (uint32_t)(t >> 56) % 5;
        if (x + c >= 2) one((x + c - 2) | sign, y);
        /* The same with a larger quotient: x = f * g * 2^k and y next to f. */
        int k = (int)(t >> 48 & 0xff) % 100;
        if (e + k < 100) one(word(f * g, e + k) | sign, y + c % 3);
        /* Subnormal divisors. */
        one(a, b & 0x807fffff);
        one(a & 0x80ffffff, b & 0x807fffff);
    }
    mpfr_clears(p, q, r, (mpfr_ptr)0);
    return report("fmodf", n);
}
