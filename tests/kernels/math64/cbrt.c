// defect: (unsigned __int128)m << 43 => (unsigned __int128)m << 42
// defect: && !asif_m64_cbrt_above(m, y + 1) => 
// defect: b = 0x0020000000000000 => b = 0x0010000000000000
// defect: n.e / 3 => (n.e + 1) / 3
// defect: if (u - 1 >= 0x7fefffffffffffff) => if (u - 1 > 0x7fefffffffffffff)
// defect [guesses]: 0x1.c71c71c71c71cp-3 => 0x1.c71c71c71c71cp-4
// defect: (w & 0x8000000000000000) + => 
// defect wide.h: + (low >> 64) => + (low >> 65)
// defect wide.h: 52 - s => 51 - s
// undefined [passing zero to __builtin_clz()]: if (u - 1 >= 0x7fefffffffffffff) => if (u > 0x7fefffffffffffff)
// undefined [index 3 out of bounds for type 'const double[3]']: n.e % 3 => n.e % 4
/* cbrt: MPFR on edges, random words, cubes, and numbers next to the cube of a midpoint. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/cbrt.h"

static unsigned long long missed, guessed;

static void one(uint64_t w) {
    double x = U2D(w), want = x;
    int finite = isfinite(x) && x != 0;
    if (finite) {
        mpfr_t a, r;
        mpfr_init2(a, 53);
        mpfr_init2(r, PRECISION);
        mpfr_set_d(a, x, MPFR_RNDN);
        int t = mpfr_cbrt(r, a, MPFR_RNDZ);
        want = to_double(r, t);
        mpfr_clears(a, r, (mpfr_ptr)0);
    }
    compare64("cbrt", D2U(as_if_cbrt_cr(x)), D2U(want), &w, 1);
    if (!finite) return;
    /* The search, which the function rarely needs, and the rate of wrong guesses. */
    asif_m64_scaled n = asif_m64_normalize(w & ~0ull >> 1);
    uint64_t e = (n.e / 3 + 664) << 52, y = D2U(fabs(want));
    compare64("the search", e + asif_m64_cbrt_search(n.m << n.e % 3), y, &w, 1);
    ++guessed;
    missed += e + asif_m64_cbrt_guess(n.m, n.e % 3) != y;
}

static void both(uint64_t w) {
    one(w);
    one(w ^ 1ull << 63);
}

/* The five words around the cube of odd * 2^e. */
static void around_cube(uint64_t odd, long e) {
    mpfr_t t, c;
    mpfr_init2(t, 64);
    mpfr_init2(c, 192);
    mpfr_set_ui(t, odd, MPFR_RNDN);
    if (mpfr_mul(c, t, t, MPFR_RNDN) || mpfr_mul(c, c, t, MPFR_RNDN)) abort();
    mpfr_mul_2si(c, c, 3 * e, MPFR_RNDN);
    uint64_t w = D2U(exact_to_double(c));
    for (int d = -2; d <= 2; d++)
        if (w + (uint64_t)d - 1 < 0x7fefffffffffffff) one((w + (uint64_t)d) | rng() << 63);
    mpfr_clears(t, c, (mpfr_ptr)0);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 1000000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) both(EDGES64[i]);
    /* Powers of two and their neighbors. The result is 2^k next below 8^k. */
    for (int e = 0; e < 0x7ff; e++)
        for (int d = -2; d <= 2; d++)
            if (e > 0 || d >= 0) both(((uint64_t)e << 52) + (uint64_t)d);
    for (int e = 0; e < 52; e++)
        for (int d = -2; d <= 2; d++) both((1ull << e) + (uint64_t)d);
    unsigned long long before = missed, start = guessed;
    for (unsigned long long i = 0; i < n; i++) {
        one(rng());
        one(rng() >> (12 + rng() % 52) | rng() << 63); /* Subnormal. */
    }
    /* A checked search can repair a poor guess. Finish all result comparisons. */
    int slow = check_guesses("cbrt", missed - before, guessed - start, n / 1000);
    for (unsigned long long i = 0; i < n / 10; i++) {
        around_cube(rng() >> 47, (long)(rng() % 660) - 350);                 /* Exact results. */
        around_cube(1ull << 53 | rng() >> 11 | 1, (long)(rng() % 660) - 385); /* Midpoints. */
    }
    /* Odd numbers of 54 bits with a cube close to a number of 53 bits: ties, almost. */
    for (unsigned long long i = 0; i < 50 * n; i++) {
        uint64_t t = 1ull << 53 | rng() >> 11 | 1;
        int r = t < 0x1.428a2f98d728bp53 ? 0 : t < 0x1.965fea53d6e3dp53 ? 1 : 2;
        unsigned __int128 rest = (unsigned __int128)t * t * t << (21 - r);
        if ((uint64_t)(rest >> 64) + (1ull << 49) < 1ull << 50)
            around_cube(t, (long)(i % 660) - 385);
    }
    return report("cbrt", 5 * n) || slow;
}
