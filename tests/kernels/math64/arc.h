/* The test of an inverse function of one argument. The program that includes this file defines
 *   FUNCTION        its name,
 *   INVERSE         the MPFR function that gives the argument back,
 *   LAST            the code of its largest result,
 *   LEAST           the first exponent of an argument that needs the shared core,
 *   MOST            the first exponent above those arguments,
 *   EXACT           the first exponent of an argument that may need the exact last step,
 *   core(v, left)   the approximation for the argument v, or for -v with `left`,
 *   exact(u, left, c)  the exact last step, for the argument with the code u and the guess c. */
#include "tests/kernels/math64/trig.h"

#define JOIN2(a, b, c) a##b##c
#define JOIN(a, b, c) JOIN2(a, b, c)
#define TEXT2(a) #a
#define TEXT(a) TEXT2(a)
#define NAME TEXT(FUNCTION)
#define MPFR JOIN(mpfr_, FUNCTION, )

static void one(uint64_t w) {
    double x = U2D(w);
    compare64(NAME, D2U(JOIN(as_if_, FUNCTION, _cr)(x)), D2U(isnan(x) ? NAN : reference(MPFR, x)),
              &w, 1);
}

/* The exact last step, for any guess below the value, not only for those that are not sure. */
static void last_step(uint64_t w) {
    uint64_t u = w & ~0ull >> 1;
    double x = U2D(w);
    if (u == 0 || u >> 52 < EXACT || u >> 52 >= MOST || u == 0x3ff0000000000000) return;
    uint64_t c = code_below(MPFR, x);
    at("the exact step of " NAME, x);
    part(exact(u, (uint32_t)(w >> 63), c) == D2U(fabs(reference(MPFR, x))), "the exact step", x);
}

/* The core. */
static void inside(uint64_t w) {
    uint64_t u = w & ~0ull >> 1;
    uint32_t left = (uint32_t)(w >> 63);
    double x = U2D(w);
    if (u >> 52 < LEAST || u >> 52 >= MOST || u == 0x3ff0000000000000) return;
    at("the core of " NAME, x);
    asif_m64_dd p = core(U2D(u), left);
    part(accurate(p, MPFR, x, 0, 68), "the core", x);
    part(fabs(p.lo) <= p.hi * 0x1p-49, "the size of the low word", x);
    asked++;
    unsure += asif_m64_dd_near(p, 67).sure == 0;
}

static void both(uint64_t w) {
    one(w);
    one(w ^ 1ull << 63);
    inside(w);
    inside(w ^ 1ull << 63);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) around(both, EDGES64[i], 3);
    /* The borders between the ways to compute a result. */
    for (int e = -60; e <= 60; e++) around(both, D2U(ldexp(1, e)), 100);
    around(both, D2U(0x1p-1022 * 3.14159265358979), 1000);
    /* The table numbers, their borders, and the arguments with these tangents. */
    for (int i = 1; i <= 256; i++) {
        double t = i / 256.0, r = sqrt(1 + t * t);
        around(both, D2U(t), 3);
        around(both, D2U(1 / t), 3);
        around(both, D2U(t / r), 3);
        around(both, D2U(1 / r), 3);
    }
    for (int e = 1; e < 2047; e++) around(both, (uint64_t)e << 52, 2);
    for (unsigned long long i = 0; i < n; i++) {
        both(rng());
        both(word(1023 - 30, 34));
        both(word(1023 - 60, 120));
        both(rng() >> 12 >> rng() % 52);                          /* Subnormal. */
        both(0x3ff0000000000000 - (rng() >> 12 >> rng() % 52)); /* Next to 1. */
        if (i % 16 == 0) last_step(word(EXACT, MOST - EXACT));
        if (i % 64 == 0) last_step(rng() >> 12 >> rng() % 52);
        /* Next to a midpoint of any size, and next to one below the largest result. */
        around(one, D2U(before_midpoint(INVERSE, rng() % LAST)) ^ (rng() & 1ull << 63), 1);
        around(one, D2U(before_midpoint(INVERSE, LAST - 1 - (rng() >> 11 >> rng() % 53))), 1);
    }
    for (unsigned long long i = 0; i < n / 2000; i++) {
        search(MPFR, word(LEAST, 1023 - LEAST), 1 << 20, 13, one);
        search(MPFR, word(1023 - 4, MOST - 1019 < 8 ? MOST - 1019 : 8), 1 << 20, 13, one);
    }
    return report(NAME, 10 * n) | !rare(NAME);
}
