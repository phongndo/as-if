// defect: g < 0x1p-60 => g < 0x1p-20
// defect: (w ^ (t.odd << 63)) => (w)
// defect: (w ^ asif_m64_d2u(t.f)) => (w)
// defect: g == 0.5 => g == 0.25
// defect: fma(d, ASIF_M64_PI_LO, p.lo) => p.lo
// defect: 1074 : 1075 - e => 1074 : 1074 - e
// defect: 0 - z.e => 1 - z.e
// defect: return c + side => return c + (side & 0)
// defect: return c + side => return c + (side | 1)
// defect tan_core.h: -x, -y, 256 - j => -x, y, 256 - j
// defect tan_core.h: 65) => 90)
// defect tan_side.h: asif_m64_shr(t, n, s) => asif_m64_shr(t, n, s + 1)
// undefined trig_turn.h [outside the range of representable values]: if (y >= 0x1p53) return (asif_m64_turn){0.0, 0}; => 
/* tanpi: MPFR on edges, random words, inputs near a midpoint of the result, and exact cases. */
#include "tests/kernels/math64/trig.h"
#include "kernels/math64/tanpi.h"

static void one(uint64_t w) {
    double x = U2D(w);
    double want = !isfinite(x) ? NAN : x == 0 ? x : reference(mpfr_tanpi, x);
    compare64("tanpi", D2U(as_if_tanpi_cr(x)), D2U(want), &w, 1);
}

/* The parts, for 0 < g < 1/2. */
static void inside(double g) {
    if (!(g > 0 && g < 0.5)) return;
    uint64_t c = code_below(mpfr_tanpi, g);
    if (g != 0.25)
        part(asif_m64_tanpi_near(g, c) == D2U(reference(mpfr_tanpi, g)), "the exact step", g);
    c = any_code();
    part(asif_m64_tanpi_near(g, c) - c <= 1, "the exact step after a wrong guess", g);
    at("the parts of tanpi", g);
    asif_m64_guess r = g < 0x1p-60 ? asif_m64_sinpi_tiny(g) : asif_m64_tanpi_guess(g);
    asked++;
    unsure += r.sure == 0;
    if (g < 0x1p-60) return;
    double n = rint(g * 512), d = g - n / 512;
    asif_m64_dd p = asif_m64_two_prod(d, ASIF_M64_PI_HI);
    double y = fma(d, ASIF_M64_PI_LO, p.lo);
    asif_m64_dd s = asif_m64_dd_norm(asif_m64_sine_core(p.hi, y, (uint32_t)n));
    asif_m64_dd t = asif_m64_dd_norm(asif_m64_sine_core(-p.hi, -y, 256 - (uint32_t)n));
    part(accurate(asif_m64_dd_div(s, t), mpfr_tanpi, g, 0, 65.16), "the quotient", g);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 300000);
    /* The exact cases of C23, F.10.1.14. */
    static const double EXACT[][2] = {
        {0.0, 0.0}, {-0.0, -0.0}, {1.0, -0.0}, {-1.0, 0.0}, {2.0, 0.0}, {-2.0, -0.0}, {3.0, -0.0},
        {-3.0, 0.0}, {0x1.8p+52, 0.0}, {-0x1p+53, -0.0}, {0.25, 1.0}, {-0.25, -1.0}, {0.75, -1.0},
        {1.25, 1.0}, {0.5, INFINITY}, {-0.5, -INFINITY}, {1.5, -INFINITY}, {-1.5, INFINITY},
        {2.5, INFINITY}, {0x1.fffffffffffffp+51, -INFINITY},
    };
    for (size_t i = 0; i < COUNT(EXACT); i++)
        compare64("tanpi", D2U(as_if_tanpi_cr(EXACT[i][0])), D2U(EXACT[i][1]),
                  (uint64_t[]){D2U(EXACT[i][0])}, 1);
    for (size_t i = 0; i < COUNT(EDGES64); i++)
        for (int s = 0; s < 2; s++) around(one, EDGES64[i] | (uint64_t)s << 63, 3);
    /* The multiples of 1/512 and the borders of the table steps, 1/1024 away. */
    for (int i = 0; i <= 2048; i++) {
        around(one, D2U(i / 1024.0), 3);
        around(one, D2U(-i / 1024.0), 3);
        around(one, D2U(i / 12.0), 3);
        inside(i / 2048.0);
    }
    around(one, D2U(0x1p-60), 100);
    around(one, D2U(0.5), 1000);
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
        if (i % 16 == 0) inside(U2D(0x3fe0000000000000 - (1 + (rng() >> 12 >> rng() % 52))));
        /* Midpoints: of any size, above 1, and with the angle in another half turn. */
        double x = before_midpoint(mpfr_atanpi, rng() % 0x3ff0000000000000);
        around(one, D2U(x), 1);
        x = before_midpoint(mpfr_atanpi, 0x3ff0000000000000 + rng() % 0x0340000000000000);
        around(one, D2U(x), 1);
        around(one, D2U((double)(rng() % 64) - 32 - x), 1);
    }
    for (unsigned long long i = 0; i < n / 3000; i++) {
        search(mpfr_tanpi, D2U((double)(rng() >> 11) * 0x1p-54), 1 << 20, 13, one);
        search(mpfr_tanpi, word(1023 - 66, 65), 1 << 20, 13, one);
        search(mpfr_tanpi, word(1, 960), 1 << 20, 16, one);
    }
    return report("tanpi", 10 * n) | !rare("tanpi");
}
