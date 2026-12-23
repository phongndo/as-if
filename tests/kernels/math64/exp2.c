// defect: x > -1075.0 => x > -1074.5
// defect: + r * 0x1.abc9e3b39803fp-56 => + 0.0
// defect: 0x200000000000000, 1 => 0x200000000000000, 0
// defect: k * 0x1p-7 => k * 0x1.0000000000001p-7
// defect exp_core.h: tl, fma(half, rh, rh), tl => tl, 0.0, tl
// defect exp_core.h: 0x1.1111111111111p-7 => 0x1.11p-7
// defect exp_core.h: bcdp+0, -0x1.bdd3413b26456p-54 => bcdp+0, 0x1.bdd3413b26456p-54
// defect power_round.h: c + side => c + (side ^ 1)
// defect power_round.h: if (c == asif_m64_nearest(f.v + 0x480000000000, f.e + k)) => if (k > -1000)
// defect power_round.h: z.e + 63 => z.e + 62
/* exp2: MPFR on edges, random words, inputs near a midpoint of the result, exact cases and both
 * borders. */
#include "tests/kernels/math64/near.h"
#include "kernels/math64/exp2.h"

static void one(uint64_t x) {
    compare64("exp2", D2U(as_if_exp2_cr(U2D(x))), D2U(reference(mpfr_exp2, U2D(x))), &x, 1);
}

static void around(uint64_t x, uint64_t n) {
    for (uint64_t i = 0; i <= 2 * n; i++) one(x - n + i);
}

/* An input in the range where the result is neither 0 nor infinite, evenly spread. */
static uint64_t inside(void) { return D2U((double)(rng() >> 11) * 0x1p-53 * 2099.0 - 1075.0); }

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 300000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) {
        around(EDGES64[i], 2);
        around(EDGES64[i] | 1ull << 63, 2);
    }
    /* Integers, with the exact results among them, and multiples of 1/256. */
    for (int k = -1080; k <= 1030; k++) around(D2U(k), 4);
    for (int k = -256 * 8; k <= 256 * 8; k++) around(D2U(k / 256.0), 1);
    around(D2U(1024.0), 1000);
    around(D2U(-1022.0), 1000);
    around(D2U(-1075.0), 1000);
    for (unsigned long long i = 0; i < n; i++) {
        one(rng());
        one(inside());
        /* Exponents from -70 to 9. */
        one((rng() & 0x800fffffffffffff) | (0x3b9 + rng() % 80) << 52);
        /* The result is subnormal. */
        one(D2U(-1022.0 - (double)(rng() >> 11) * 0x1p-53 * 53.0));
        /* A midpoint of any size, and one just above or below 1. */
        uint64_t c = rng() % 0x7fefffffffffffff, w = rng() >> 12 >> rng() % 52;
        if (rng() % 8 == 0) c = rng() >> 12 >> rng() % 52;
        around(D2U(before_midpoint(mpfr_log2, c)), 1);
        around(D2U(before_midpoint(mpfr_log2, 0x3ff0000000000000 + w)), 1);
        around(D2U(before_midpoint(mpfr_log2, 0x3fefffffffffffff - w)), 1);
    }
    for (unsigned long long i = 0; i < n / 2000; i++) {
        search(mpfr_exp2, inside(), 1 << 20, 16, one);
        search(mpfr_exp2, (rng() & 0x800fffffffffffff) | (0x3e9 + rng() % 32) << 52, 1 << 20, 16,
               one);
    }
    return report("exp2", 10 * n);
}
