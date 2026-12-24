// defect: u < 0x3e40000000000000 => u < 0x3e50000000000000
// defect: (uint64_t)t.q << 63 => (uint64_t)t.q << 62
// defect: e > 1022 ? 0 : 1022 - e => 0
// defect: 0 - z.e => 1 - z.e
// defect: return c + side => return c + (side & 0)
// defect: return c + side => return c + (side | 1)
// defect tan_core.h: -x, -y, 256 - j => -x, y, 256 - j
// defect tan_core.h: 256 - j => 255 - j
// defect tan_core.h: 65) => 90)
// defect tan_core.h: asif_m64_dd_norm(asif_m64_sine_core(-x, -y, 256 - j)) => asif_m64_sine_core(-x, -y, 256 - j)
// defect tan_side.h: if (flip != 0) => if (flip == 0)
// defect trig_reduce.h: (uint64_t)b ^ flip => (uint64_t)b
// defect trig_reduce.h: v.lo + z => z
// undefined [out of bounds]: if (u < 0x3e40000000000000) return x; => 
/* tan: MPFR on edges, random words, inputs near a midpoint, and inputs near a multiple of pi/2. */
#include "tests/kernels/math64/trig.h"
#include "kernels/math64/tan.h"

static void one(uint64_t w) {
    double x = U2D(w);
    double want = !isfinite(x) ? NAN : x == 0 ? x : reference(mpfr_tan, x);
    compare64("tan", D2U(as_if_tan_cr(x)), D2U(want), &w, 1);
}

/* The parts, for x >= 2^-27. */
static void inside(double x, int exact) {
    uint64_t u = D2U(x);
    at("the parts of tan", x);
    if (exact) {
        uint64_t c = code_below(mpfr_tan, x);
        part(asif_m64_tan_near(u, c) == D2U(fabs(reference(mpfr_tan, x))), "the exact step", x);
        c = any_code();
        part(asif_m64_tan_near(u, c) - c <= 1, "the exact step after a wrong guess", x);
    }
    asif_m64_angle t = asif_m64_quarter_turns(0, u);
    asif_m64_dd s = asif_m64_dd_norm(asif_m64_sine_core(t.r.hi, t.r.lo, t.j));
    asif_m64_dd c = asif_m64_dd_norm(asif_m64_sine_core(-t.r.hi, -t.r.lo, 256 - t.j));
    part(accurate(asif_m64_dd_div(s, c), mpfr_tan, x, 0, 65.16), "the quotient", x);
    asked++;
    unsure += asif_m64_tan_guess(t.r.hi, t.r.lo, t.j).sure == 0;
}

static void both(uint64_t w) {
    one(w);
    one(w ^ 1ull << 63);
    if (w >= 0x3e40000000000000 && w < 0x7ff0000000000000) inside(U2D(w), 0);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) around(both, EDGES64[i], 3);
    around(both, 0x3e40000000000000, 1000);
    around(both, 0x3e50000000000000, 1000);
    around(both, 0x3e60000000000000, 1000);
    /* Near multiples of pi/4. The numbers closest to pi/2 modulo pi have the largest results. */
    for (uint64_t k = 1; k <= 8192; k++) {
        around(both, D2U(turned(k, -1, 0)), 1);
        around(both, D2U(turned(k, -9, 0)), 1); /* The borders of the table steps. */
    }
    for (int e = -50; e < 972; e++) {
        around(both, D2U(closest(e)), 1);
        inside(closest(e), 1);
    }
    for (int e = 1; e < 2047; e++) around(both, (uint64_t)e << 52, 2);
    for (unsigned long long i = 0; i < n; i++) {
        both(rng() & ~0ull >> 1);
        both(word(1023 - 30, 34) & ~0ull >> 1);
        both(word(1023 - 30, 80) & ~0ull >> 1);
        if (i % 16 == 0) inside(U2D(word(1023 - 27, 1050) & ~0ull >> 1), 1);
        if (i % 4 == 0) both(D2U(turned(rng() >> 11, (long)(rng() % 950), 0)));
        double x = before_midpoint(mpfr_atan, 0x3e40000000000000 + rng() % 0x0360000000000000);
        around(one, D2U(x), 1);
        x = before_midpoint(mpfr_atan, 0x3ff0000000000000 - (rng() >> 12 >> rng() % 52));
        around(one, D2U(x), 1);
        around(one, D2U(turned(rng() % 64, 1, x)), 1);
        around(one, D2U(turned(rng() % 64, 1, -x)), 1);
    }
    for (unsigned long long i = 0; i < n / 2000; i++) {
        search(mpfr_tan, word(1023 - 26, 26), 1 << 20, 13, one);
        search(mpfr_tan, word(1023 - 3, 5), 1 << 20, 13, one);
        search(mpfr_tan, word(1023 + 2, 1000), 1 << 20, 13, one);
    }
    return report("tan", 10 * n) | !rare("tan");
}
