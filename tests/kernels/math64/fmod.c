// defect: m, 64, n) => m, 63, n)
// defect: d % 64, n) => d % 32, n)
// defect: if (s < 12) => if (s < 13)
// defect: b <= 0x7ff0000000000000 => b < 0x7ff0000000000000
// defect: a < b && => a <= b &&
// defect: i = i - 1 => i = i - 0
// defect: if (j < z) => if (j + 1 < z)
// defect: return asif_m64_u2d(sign) => return asif_m64_u2d(0)
// defect: a >= 0x7ff0000000000000 || => a > 0x7ff0000000000000 ||
// undefined [division by zero]:  || b == 0) => )
// undefined [passing zero to __builtin_clz()]: if (m == 0) return asif_m64_u2d(sign); => ;
/* fmod: the exact remainder of MPFR on edges, random words, multiples and their neighbors. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/fmod.h"

static mpfr_t p, q, r;

static void one(uint64_t a, uint64_t b) {
    double x = U2D(a), y = U2D(b), want;
    if (!isfinite(x) || isnan(y) || y == 0) {
        want = NAN;
    } else if (isinf(y)) {
        want = x;
    } else {
        mpfr_set_d(p, x, MPFR_RNDN);
        mpfr_set_d(q, y, MPFR_RNDN);
        if (mpfr_fmod(r, p, q, MPFR_RNDZ)) abort(); /* The remainder has at most 53 bits. */
        want = copysign(mpfr_zero_p(r) ? 0.0 : exact_to_double(r), x);
    }
    compare64("fmod", D2U(as_if_fmod_cr(x, y)), D2U(want), (uint64_t[]){a, b}, 2);
}

/* m * 2^e as a word, for a double. */
static uint64_t word(uint64_t m, int e) { return D2U(ldexp((double)m, e)); }

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 2000000);
    const uint64_t top = 1ull << 63, keep = 0x800fffffffffffff;
    mpfr_inits2(53, p, q, r, (mpfr_ptr)0);
    for (size_t i = 0; i < 2 * COUNT(EDGES64); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES64); j++)
            one(EDGES64[i / 2] | (uint64_t)(i & 1) << 63, EDGES64[j / 2] | (uint64_t)(j & 1) << 63);
    /* Every difference of the exponents, so every number of steps, from both ends of the range. */
    for (uint64_t i = 0; i < 2047; i++)
        for (int k = 0; k < 40; k++) {
            uint64_t s = rng(), t = rng(), j = k < 20 ? 0 : t >> 20 & 0x7ff;
            j = j > i ? i : j;
            one((s & keep) | i << 52, (t & keep) | j << 52);
            one((s & keep) | (2046 - j) << 52, (t & keep) | (2046 - i) << 52);
        }
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t a = rng(), b = rng(), t = rng(), sign = t & top;
        one(a, b);
        /* Quotients below 2^14, around the switch from 64 to 128 bits. */
        uint64_t near = (b & ~top) + (t & 0x00dfffffffffffff);
        one(near | sign, b);
        /* A multiple of y, and its neighbors. Both factors have few bits. */
        int bits = 1 + (int)((t >> 32) % 52), e = (int)(t >> 40) % 1900 - 1074;
        uint64_t f = 1 + (a >> 8) % (1ull << bits), g = 1 + (b >> 8) % (1ull << (53 - bits));
        uint64_t x = word(f * g, e), y = word(f, e), c = (t >> 56) % 5;
        if (x + c >= 2) one((x + c - 2) | sign, y);
        /* The same with a larger quotient: x = f * g * 2^k and y next to f. */
        int k = (int)(t >> 20 & 0xfff) % 1000;
        if (e + k < 960) one(word(f * g, e + k) | sign, y + c % 3);
        /* Subnormal divisors, also with few bits, and subnormal numbers. */
        one(a, b & keep);
        one(a, (b & keep & ~top) >> (t % 52));
        one(a & 0x801fffffffffffff, (b & 0x801fffffffffffff) >> (t % 50));
    }
    mpfr_clears(p, q, r, (mpfr_ptr)0);
    return report("fmod", n);
}
