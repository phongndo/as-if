/* The test of sin or cos. FUNCTION is the name and COSINE the argument of the shared parts. */
#include "tests/kernels/math64/trig.h"
#include "kernels/math64/sin.h"
#include "kernels/math64/cos.h"

#define JOIN2(a, b, c) a##b##c
#define JOIN(a, b, c) JOIN2(a, b, c)
#define TEXT2(a) #a
#define TEXT(a) TEXT2(a)
#define NAME TEXT(FUNCTION)
#define MPFR JOIN(mpfr_, FUNCTION, )
#define ARC JOIN(mpfr_a, FUNCTION, )

static void one(uint64_t w) {
    double x = U2D(w);
    double want = !isfinite(x) ? NAN : COSINE == 0 && x == 0 ? x : reference(MPFR, x);
    compare64(NAME, D2U(JOIN(as_if_, FUNCTION, _cr)(x)), D2U(want), &w, 1);
}

/* The parts, for x >= 2^-26. */
static void inside(double x, int exact) {
    uint64_t u = D2U(x);
    at("the parts of " NAME, x);
    if (exact) {
        uint64_t c = code_below(MPFR, x);
        part(asif_m64_trig_near(COSINE, u, c) == D2U(fabs(reference(MPFR, x))), "the exact step", x);
    }
    asif_m64_angle t = asif_m64_quarter_turns(COSINE, u);
    asif_m64_dd p = asif_m64_sine_core(t.r.hi, t.r.lo, t.j);
    part(accurate(p, MPFR, x, 0, 66.5), "the core", x);
    asked++;
    unsure += asif_m64_sine_round(p).sure == 0;
}

static void both(uint64_t w) {
    one(w);
    one(w ^ 1ull << 63);
    if (w >= 0x3e50000000000000 && w < 0x7ff0000000000000) inside(U2D(w), 0);
}

/* All the accuracy of such a number has to come from the reduction. */
static void close_one(int e) {
    double x = closest(e);
    both(D2U(x));
    asif_m64_angle t = asif_m64_quarter_turns(COSINE, D2U(x));
    if (t.j == 0) part(accurate(t.r, MPFR, x, 0, 73), "the reduction", x);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) around(both, EDGES64[i], 3);
    around(both, 0x3e40000000000000, 1000);
    around(both, 0x3e50000000000000, 1000);
    around(both, 0x3e60000000000000, 1000);
    /* The closest number to a multiple of pi/2, multiples of it, and close ones of other sizes. */
    static const double CLOSE[] = {
        6381956970095103.0 * 0x1p797, 6381956970095103.0 * 0x1p798, 0x1.921fb54442d18p+0,
        0x1.921fb54442d18p+1, 0x1.2d97c7f3321d2p+2, 0x1.921fb54442d18p+30, 0x1.6ac5b262ca1ffp+849,
    };
    for (size_t i = 0; i < COUNT(CLOSE); i++) around(both, D2U(CLOSE[i]), 2);
    for (uint64_t k = 1; k <= 4096; k++) {
        around(both, D2U(turned(k, 0, 0)), 1);
        around(both, D2U(turned(k, -9, 0)), 1); /* The borders of the table steps. */
    }
    for (int e = -50; e < 972; e++) close_one(e);
    for (int e = 1; e < 2047; e++) around(both, (uint64_t)e << 52, 2);
    for (unsigned long long i = 0; i < n; i++) {
        both(rng() & ~0ull >> 1);
        both(word(1023 - 30, 34) & ~0ull >> 1);
        both(word(1023 - 30, 80) & ~0ull >> 1);
        if (i % 16 == 0) inside(U2D(word(1023 - 26, 1040) & ~0ull >> 1), 1);
        if (i % 64 == 0) {
            uint64_t c = any_code(), u = word(1023 - 27, 1050) & ~0ull >> 1;
            part(asif_m64_trig_near(COSINE, u, c) - c <= 1, "the exact step after a wrong guess",
                 U2D(u));
        }
        if (i % 4 == 0) both(D2U(turned(rng() >> 11, (long)(rng() % 950), 0)));
        double x = before_midpoint(ARC, 0x3e50000000000000 + rng() % 0x01a0000000000000);
        if (x >= 0x1p-26) around(one, D2U(x), 1);
        x = before_midpoint(ARC, 0x3fefffffffffffff - (rng() >> 12 >> rng() % 52));
        around(one, D2U(x), 1);
        around(one, D2U(turned(rng() % 64, 1, x)), 1);
        around(one, D2U(turned(rng() % 64, 1, -x)), 1);
    }
    for (unsigned long long i = 0; i < n / 2000; i++) {
        search(MPFR, word(1023 - 26, 26), 1 << 20, 13, one);
        search(MPFR, word(1023 - 3, 5), 1 << 20, 13, one);
        search(MPFR, word(1023 + 2, 1000), 1 << 20, 13, one);
    }
    return report(NAME, 10 * n) | !rare(NAME);
}
