// defect: t.odd << 63 => t.odd << 62
// defect: g < 0x1p-29 => g < 0x1p-27
// defect trig_turn.h: y >= 0x1p53 => y >= 0x1p52
// defect trig_turn.h: cosine != 0 ? 256 - i : i => i
// defect trig_turn.h: cosine != 0 ? -r : r => r
// defect trig_turn.h: asif_m64_sinpi_above(cosine, => asif_m64_sinpi_above(cosine & 0,
// defect trig_turn.h: z.m >> 10 => z.m >> 11
// defect trig_turn.h: g * 512.0 => g * 511.0
// defect trig_core.h: ASIF_M64_SINE[256 - i][1] => ASIF_M64_SINE[i][1]
// defect trig_core.h: -0x1.5555555555555p-3 => -0x1.5555555555p-3
// defect trig_core.h: p.hi * 0x1p-66 => p.hi * 0x1p-90
// defect trig_core.h: c == d ? 1 : 0 => c == d ? 1 : 1
// undefined trig_turn.h [outside the range of representable values]: if (y >= 0x1p53) return (asif_m64_turn){0.0, 0}; => 
// modes trig_turn.h [no result within 10 seconds]: & 2047) => & 0xfffff)
/* cospi: MPFR on edges, random words, inputs near a midpoint of the result, and exact cases. */
#include "tests/kernels/math64/trig.h"
#include "kernels/math64/cospi.h"

static void one(uint64_t w) {
    double x = U2D(w), want;
    if (!isfinite(x)) want = NAN;
    else if (fabs(x) < 0x1p52 && fabs(x - rint(x)) == 0.5) want = 0.0;
    else want = reference(mpfr_cospi, x);
    compare64("cospi", D2U(as_if_cospi_cr(x)), D2U(want), &w, 1);
}

/* The parts, for 0 < g < 1/2. */
static void inside(double g) {
    if (!(g > 0 && g < 0.5)) return;
    uint64_t c = code_below(mpfr_cospi, g);
    part(asif_m64_sinpi_near(1, g, c) == D2U(reference(mpfr_cospi, g)), "the exact step", g);
    c = any_code();
    part(asif_m64_sinpi_near(1, g, c) - c <= 1, "the exact step after a wrong guess", g);
    at("the parts of cospi", g);
    asked++;
    unsure += asif_m64_sinpi_guess(1, g).sure == 0;
    double n = rint(g * 512), d = n / 512 - g;
    asif_m64_dd p = asif_m64_two_prod(d, ASIF_M64_PI_HI);
    p = asif_m64_sine_core(p.hi, fma(d, ASIF_M64_PI_LO, p.lo), 256 - (uint32_t)n);
    part(accurate(p, mpfr_cospi, g, 0, 66.5), "the core", g);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 300000);
    for (size_t i = 0; i < COUNT(EDGES64); i++)
        for (int s = 0; s < 2; s++) around(one, EDGES64[i] | (uint64_t)s << 63, 3);
    for (int i = 0; i <= 2048; i++) {
        around(one, D2U(i / 1024.0), 3);
        around(one, D2U(-i / 1024.0), 3);
        around(one, D2U(i / 6.0), 3);
        around(one, D2U(0x1p52 + i), 3);
        inside(i / 2048.0);
    }
    for (unsigned long long i = 0; i < n; i++) {
        one(rng());
        one(word(1023 - 40, 40));
        one(word(1023 - 12, 66));
        one(D2U((double)(int64_t)rng() * 0x1p-11));
        double u = (double)(rng() >> 11) * 0x1p-53;
        if (i % 4 == 0) inside(u / 2);
        if (i % 16 == 0) inside(0.5 - U2D(word(1023 - 54, 53) & ~0ull >> 1));
        if (i % 16 == 0) inside(U2D(word(1023 - 60, 59) & ~0ull >> 1));
        double x = before_midpoint(mpfr_acospi, 0x3ca0000000000000 + rng() % 0x0350000000000000);
        around(one, D2U(x), 1);
        x = before_midpoint(mpfr_acospi, 0x3fefffffffffffff - (rng() >> 12 >> rng() % 52));
        around(one, D2U(x), 1);
        around(one, D2U((double)(rng() % 64) - 32 - x), 1);
    }
    for (unsigned long long i = 0; i < n / 3000; i++) {
        search(mpfr_cospi, D2U((double)(rng() >> 11) * 0x1p-54), 1 << 20, 13, one);
        search(mpfr_cospi, word(1023 - 20, 19), 1 << 20, 13, one);
        search(mpfr_cospi, D2U(0.5 - U2D(word(1023 - 50, 48) & ~0ull >> 1)), 1 << 20, 13, one);
    }
    return report("cospi", 10 * n) | !rare("cospi");
}
