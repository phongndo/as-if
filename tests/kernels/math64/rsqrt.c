// defect: >> 96 == 0 => >> 97 == 0
// defect: b = 0x0020000000000000 => b = 0x0010000000000000
// defect: n.e % 2 => (n.e + 1) % 2
// defect: if (u - 1 >= 0x7fefffffffffffff) => if (u - 1 >= 0x7ff0000000000000)
// defect [guesses]: 0.5 * y => 0.25 * y
// defect [guesses]: fma(y, y, -h) => 0.0
// defect: 1558 - => 1557 -
// defect wide.h: (u & 0x000fffffffffffff) => (u & 0x0007ffffffffffff)
// defect wide.h: clzll(u) - 11 => clzll(u) - 10
// undefined [passing zero to __builtin_clz()]: if (u - 1 >= 0x7fefffffffffffff) return 1.0 / sqrt(x); => 
/* 1/sqrt(x): MPFR on edges, random words, squares, and numbers next to 1/t^2 for a midpoint t. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/rsqrt.h"

static unsigned long long missed, guessed;

static void one(uint64_t w) {
    double x = U2D(w), want;
    if (!isfinite(x) || x <= 0) {
        want = x == 0 ? copysign(INFINITY, x) : x > 0 ? 0.0 : NAN;
    } else {
        mpfr_t a, r;
        mpfr_init2(a, 53);
        mpfr_init2(r, PRECISION);
        mpfr_set_d(a, x, MPFR_RNDN);
        int t = mpfr_rec_sqrt(r, a, MPFR_RNDZ);
        want = to_double(r, t);
        mpfr_clears(a, r, (mpfr_ptr)0);
    }
    compare64("rsqrt", D2U(as_if_rsqrt_cr(x)), D2U(want), &w, 1);
    if (!isfinite(x) || x <= 0) return;
    /* The search, which the function almost never needs, and the rate of wrong guesses. */
    asif_m64_scaled n = asif_m64_normalize(w);
    uint64_t e = (1558 - n.e / 2) << 52, y = D2U(want);
    compare64("the search", e + asif_m64_rsqrt_search(n.m << n.e % 2), y, &w, 1);
    ++guessed;
    missed += e + asif_m64_rsqrt_guess(n.m, n.e % 2) != y;
}

/* The five words around 1/(t * 2^e)^2. */
static void around_square(uint64_t t, long e) {
    mpfr_t c;
    mpfr_init2(c, PRECISION);
    mpfr_set_ui(c, t, MPFR_RNDN);
    mpfr_mul_2si(c, c, e, MPFR_RNDN);
    mpfr_sqr(c, c, MPFR_RNDN);
    mpfr_ui_div(c, 1, c, MPFR_RNDN);
    uint64_t w = D2U(exact_to_double(c));
    for (int d = -2; d <= 2; d++)
        if (w + (uint64_t)d - 1 < 0x7fefffffffffffff) one(w + (uint64_t)d);
    mpfr_clear(c);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 1000000);
    for (size_t i = 0; i < 2 * COUNT(EDGES64); i++) one(EDGES64[i / 2] | (uint64_t)i << 63);
    /* Powers of two and their neighbors. The powers of four have exact results. */
    for (int e = 0; e < 0x7ff; e++)
        for (int d = -2; d <= 2; d++)
            if (e > 0 || d >= 0) one(((uint64_t)e << 52) + (uint64_t)d);
    for (int e = 0; e < 52; e++)
        for (int d = -2; d <= 2; d++) one((1ull << e) + (uint64_t)d);
    unsigned long long before = missed, start = guessed;
    for (unsigned long long i = 0; i < n; i++) {
        uint64_t w = rng();
        one(i % 16 ? w & ~0ull >> 1 : w);
        one(rng() >> (12 + rng() % 52)); /* Subnormal. */
    }
    /* A checked search can repair a poor guess. Finish all result comparisons. */
    int slow = check_guesses("rsqrt", missed - before, guessed - start, n / 1000);
    for (unsigned long long i = 0; i < n / 10; i++) {
        around_square(rng() >> 38, (long)(rng() % 1000) - 512);
        around_square(1ull << 53 | rng() >> 11 | 1, (long)(rng() % 1040) - 565); /* Midpoints. */
    }
    /* Odd numbers t of 54 bits with 2^160/t^2 close to a number of 53 bits: ties, almost. */
    for (unsigned long long i = 0; i < 50 * n; i++) {
        uint64_t t = 1ull << 53 | rng() >> 11 | 1;
        unsigned __int128 s = (unsigned __int128)t * t;
        uint64_t m = (uint64_t)(0x1p160 / ((double)t * (double)t));
        uint64_t rest = (uint64_t)((0 - s * m) >> 64); /* s >> 64 is at least 2^42. */
        if ((m < 1ull << 53 || m % 2 == 0) && rest + (1ull << 30) < 1ull << 31)
            around_square(t, (long)(i % 1040) - 565);
    }
    return report("rsqrt", 4 * n) || slow;
}
