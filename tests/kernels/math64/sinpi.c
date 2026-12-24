// defect: g < 0x1p-60 => g < 0x1p-20
// defect: ^ (t.odd << 63) => 
// defect: ^ asif_m64_d2u(t.f) => 
// defect trig_turn.h: fma(t, ASIF_M64_PI_LO, p.lo) => p.lo
// defect trig_turn.h: p.lo)}, -1000) => p.lo)}, -999)
// defect trig_turn.h: 1074 : 1075 - e => 1074 : 1074 - e
// defect trig_turn.h: return c + side => return c + (side & 0)
// defect trig_turn.h: return c + side => return c + (side | 1)
// defect trig_turn.h: fma(d, ASIF_M64_PI_LO, p.lo) => fma(d, ASIF_M64_PI_LO, 0.0)
// defect trig_core.h: (p.lo + h.lo) => (p.lo - h.lo)
// defect trig_core.h: fma(cl, x, sl) => fma(0.0 * cl, x, sl)
// defect trig_core.h: -0x1.6c16c16c16c17p-10 => 0.0
// defect trig_core.h: -0x1.a01a01a01a01ap-13 => 0.0
// defect trig_core.h: {0x1.2d936bbe30efdp-6, 0x1.b5f91ee371d64p-61} => {0x1.2d936bbe30efdp-6, -0x1.b5f91ee371d64p-61}
// defect trig_core.h: p.hi * 0x1p-66 => p.hi * 0x1p-90
// defect trig_core.h: f.v >> 66 => f.v >> 90
// undefined round.h [outside the range of representable values of type 'long]: fabs(s) < 0x1p63 ? (int64_t)s : 0 => (int64_t)s
// modes trig_core.h [index 343 out of bounds for type 'const double[257][2]']: j > 256 ? 256 : j => j
/* sinpi: MPFR on edges, random words, inputs near a midpoint of the result, and exact cases. */
#include "tests/kernels/math64/trig.h"
#include "kernels/math64/sinpi.h"

static void one(uint64_t w) {
    double x = U2D(w), want;
    if (!isfinite(x)) want = NAN;
    else if (rint(x) == x) want = copysign(0.0, x);
    else want = reference(mpfr_sinpi, x);
    compare64("sinpi", D2U(as_if_sinpi_cr(x)), D2U(want), &w, 1);
}

/* The parts, for 0 < g < 1/2. */
static void inside(double g) {
    if (!(g > 0 && g < 0.5)) return;
    uint64_t c = code_below(mpfr_sinpi, g);
    part(asif_m64_sinpi_near(0, g, c) == D2U(reference(mpfr_sinpi, g)), "the exact step", g);
    c = any_code();
    part(asif_m64_sinpi_near(0, g, c) - c <= 1, "the exact step after a wrong guess", g);
    at("the parts of sinpi", g);
    asif_m64_guess r = g < 0x1p-60 ? asif_m64_sinpi_tiny(g) : asif_m64_sinpi_guess(0, g);
    asked++;
    unsure += r.sure == 0;
    if (g < 0x1p-60) return;
    double n = rint(g * 512), d = g - n / 512;
    asif_m64_dd p = asif_m64_two_prod(d, ASIF_M64_PI_HI);
    p = asif_m64_sine_core(p.hi, fma(d, ASIF_M64_PI_LO, p.lo), (uint32_t)n);
    part(accurate(p, mpfr_sinpi, g, 0, 66.5), "the core", g);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 300000);
    one(0x3ff54c44c79f1fe9); /* Rounding upward gives a row after the table. */
    /* A second part that is too large does not count. */
    part(asif_m64_to_fix(1.0, 1.0).v == (unsigned __int128)1 << 113, "asif_m64_to_fix", 1.0);
    for (size_t i = 0; i < COUNT(EDGES64); i++)
        for (int s = 0; s < 2; s++) around(one, EDGES64[i] | (uint64_t)s << 63, 3);
    /* The multiples of 1/512 and the borders of the table steps, 1/1024 away. */
    for (int i = 0; i <= 2048; i++) {
        around(one, D2U(i / 1024.0), 3);
        around(one, D2U(-i / 1024.0), 3);
        around(one, D2U(i / 6.0), 3);
        inside(i / 2048.0);
    }
    around(one, D2U(0x1p-60), 100);
    around(one, D2U(0x1p-1022 / 3.14159265358979), 1000);
    for (unsigned long long i = 0; i < n; i++) {
        one(rng());
        one(word(1023 - 70, 70));
        one(word(1023 - 12, 66));
        one(rng() >> 12 >> rng() % 52 | rng() << 63); /* Subnormal. */
        one(D2U((double)(int64_t)rng() * 0x1p-11));
        double u = (double)(rng() >> 11) * 0x1p-53;
        if (i % 4 == 0) inside(u / 2);
        if (i % 16 == 0) inside(U2D(word(1, 1021) & ~0ull >> 1));
        /* Midpoints: of any size, next to 1, and with the angle in another half turn. */
        double x = before_midpoint(mpfr_asinpi, rng() % 0x3ff0000000000000);
        around(one, D2U(x), 1);
        x = before_midpoint(mpfr_asinpi, 0x3fefffffffffffff - (rng() >> 12 >> rng() % 52));
        around(one, D2U(x), 1);
        around(one, D2U((double)(rng() % 64) - 32 - x), 1);
    }
    for (unsigned long long i = 0; i < n / 3000; i++) {
        search(mpfr_sinpi, D2U((double)(rng() >> 11) * 0x1p-54), 1 << 20, 13, one);
        search(mpfr_sinpi, word(1023 - 66, 65), 1 << 20, 13, one);
        search(mpfr_sinpi, word(1, 960), 1 << 20, 16, one);
    }
    return report("sinpi", 10 * n) | !rare("sinpi");
}
