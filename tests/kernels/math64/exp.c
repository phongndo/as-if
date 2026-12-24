// defect: r.hi, r.lo => r.hi, 0.0
// defect: x > -746.0 => x > -744.0
// defect: k * -0x1.cf79abc9e3b3ap-47 => k * -0x1.cf79abp-47
// defect exp_core.h: fma(rl, rh, rl) => rl - rl
// defect exp_core.h: + p.lo + h.lo => + h.lo
// defect exp_core.h: 0x1.6c16c16c16c17p-10 => 0.0
// defect power_round.h: c + side => c + (side & 0)
// defect power_round.h: c + side => c + (side | 1)
// defect power_round.h: p.lo + 0x1.5p-69 => p.lo + 0x1.5p-90
// defect power_round.h: k >= -1021 => k >= -1022
// defect power_round.h: e == 0 ? 1074 : 1075 - e => 1074 - e
// undefined [outside the range of representable values of type 'int']: x > -746.0 && x <= 0x1.62e42fefa39efp+9 => x == x
// undefined [out of bounds for type 'const double[128][2]']: (uint32_t)n & 127 => (uint32_t)n & 255
// undefined power_round.h [left shift of negative value]: (uint64_t)(int64_t)k << 52 => (uint64_t)((int64_t)k << 52)
// undefined round.h [signed integer overflow]: ((uint64_t)b << 53) => ((uint64_t)(b * 0x200000) << 32)
/* exp: MPFR on edges, random words, inputs near a midpoint of the result, and both borders. */
#include "tests/kernels/math64/near.h"
#include "kernels/math64/exp.h"

static void one(uint64_t x) {
    compare64("exp", D2U(as_if_exp_cr(U2D(x))), D2U(reference(mpfr_exp, U2D(x))), &x, 1);
}

static void around(uint64_t x, uint64_t n) {
    for (uint64_t i = 0; i <= 2 * n; i++) one(x - n + i);
}

/* An input in the range where the result is neither 0 nor infinite, evenly spread. */
static uint64_t inside(void) { return D2U((double)(rng() >> 11) * 0x1p-53 * 1454.92 - 745.135); }

/* The exact step must return for a wrong code c, which another rounding mode can give. */
static void wrong_guess(uint64_t x) {
    uint64_t c = rng() % 0x7ff0000000000001;
    note("power_near", (uint64_t[]){x, c}, 2);
    uint64_t v = D2U(asif_m64_power_near(c, U2D(x), 0, 0)) - c;
    compare64("power_near", v & ~1ull, 0, (uint64_t[]){x, c}, 2);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 300000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) {
        around(EDGES64[i], 2);
        around(EDGES64[i] | 1ull << 63, 2);
    }
    /* The borders: overflow, the least normal number, half of the least number, and zero. */
    around(D2U(0x1.62e42fefa39efp+9), 1000);
    around(D2U(-0x1.6232bdd7abcd2p+9), 1000);
    around(D2U(-0x1.74910d52d3051p+9), 1000);
    around(D2U(-746.0), 100);
    /* The worst inputs of two papers, by distance to a midpoint. */
    around(D2U(0x1.9e9cbbfd6080bp-31), 10);
    for (unsigned long long i = 0; i < n; i++) {
        one(rng());
        one(inside());
        if (i % 16 == 0) wrong_guess(inside());
        /* Exponents from -70 to 9. */
        one((rng() & 0x800fffffffffffff) | (0x3b9 + rng() % 80) << 52);
        /* The result is subnormal. */
        one(D2U(-708.39 - (double)(rng() >> 11) * 0x1p-53 * 36.75));
        /* A midpoint of any size, and one just above or below 1. */
        uint64_t c = rng() % 0x7fefffffffffffff, w = rng() >> 12 >> rng() % 52;
        if (rng() % 8 == 0) c = rng() >> 12 >> rng() % 52;
        around(D2U(before_midpoint(mpfr_log, c)), 1);
        around(D2U(before_midpoint(mpfr_log, 0x3ff0000000000000 + w)), 1);
        around(D2U(before_midpoint(mpfr_log, 0x3fefffffffffffff - w)), 1);
    }
    for (unsigned long long i = 0; i < n / 2000; i++) {
        search(mpfr_exp, inside(), 1 << 20, 16, one);
        search(mpfr_exp, (rng() & 0x800fffffffffffff) | (0x3e9 + rng() % 32) << 52, 1 << 20, 16,
               one);
    }
    return report("exp", 10 * n);
}
