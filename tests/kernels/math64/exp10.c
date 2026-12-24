// defect: x > -324.0 => x > -323.0
// defect: 0x1.52d02c7e14af6p+76 => 0x1.52d02c7e14af7p+76
// defect: k * 0x1.3441350ap-9 => k * 0x1.34413509p-9
// defect: fma(k, 0x1.348e4c44056f6p-45, => fma(k, 0x1.348e4c4p-45,
// defect: fma(d, -0x1.f48ad494ea3e9p-53, a.lo) => a.lo
// defect: 0x280000000000000, 3 => 0x280000000000000, 2
// defect exp_core.h: 0x1.1111111111111p-7 => 0x1.11p-7
// defect power_round.h: c + side => c + (side ^ 1)
// defect power_round.h: if (c == asif_m64_nearest(f.v + 0x480000000000, f.e + k)) => if (k > -1000)
// undefined [outside the range of representable values of type 'int']: x <= 0x1.34413509f79fep+8 && x > -324.0 => x == x
// undefined [out of bounds for type 'const double[128][2]']: (uint32_t)n & 127 => (uint32_t)n & 255
// modes [out of bounds for type 'const double[128][2]']: (uint32_t)n & 127 => (uint32_t)(n - 128 * (int)rint(k / 128 - 0.498))
/* exp10: MPFR on edges, random words, inputs near a midpoint of the result, integers and both
 * borders. */
#include "tests/kernels/math64/near.h"
#include "kernels/math64/exp10.h"

static void one(uint64_t x) {
    compare64("exp10", D2U(as_if_exp10_cr(U2D(x))), D2U(reference(mpfr_exp10, U2D(x))), &x, 1);
}

static void around(uint64_t x, uint64_t n) {
    for (uint64_t i = 0; i <= 2 * n; i++) one(x - n + i);
}

/* An input in the range where the result is neither 0 nor infinite, evenly spread. */
static uint64_t inside(void) { return D2U((double)(rng() >> 11) * 0x1p-53 * 631.86 - 323.607); }

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 300000);
    for (size_t i = 0; i < COUNT(EDGES64); i++) {
        around(EDGES64[i], 2);
        around(EDGES64[i] | 1ull << 63, 2);
    }
    /* Integers, with the exact results and the midpoint 10^23 among them, and other short numbers. */
    for (int k = -330; k <= 310; k++) around(D2U(k), 100);
    for (int k = -256 * 24; k <= 256 * 24; k++) around(D2U(k / 256.0), 1);
    double p = 1.0;
    for (int k = 0; k <= 22; k++, p *= 10.0) {
        uint64_t x = D2U(k);
        compare64("exp10", D2U(as_if_exp10_cr((double)k)), D2U(p), &x, 1);
    }
    /* The borders: overflow, the least normal number, half of the least number, and zero. */
    around(D2U(0x1.34413509f79fep+8), 1000);
    around(D2U(-0x1.33a7146f72a42p+8), 1000);
    around(D2U(-0x1.439b746e36b52p+8), 1000);
    around(D2U(-324.0), 100);
    for (unsigned long long i = 0; i < n; i++) {
        one(rng());
        one(inside());
        /* Exponents from -70 to 9. */
        one((rng() & 0x800fffffffffffff) | (0x3b9 + rng() % 80) << 52);
        /* The result is subnormal. */
        one(D2U(-307.65 - (double)(rng() >> 11) * 0x1p-53 * 15.96));
        /* A midpoint of any size, and one just above or below 1. */
        uint64_t c = rng() % 0x7fefffffffffffff, w = rng() >> 12 >> rng() % 52;
        if (rng() % 8 == 0) c = rng() >> 12 >> rng() % 52;
        around(D2U(before_midpoint(mpfr_log10, c)), 1);
        around(D2U(before_midpoint(mpfr_log10, 0x3ff0000000000000 + w)), 1);
        around(D2U(before_midpoint(mpfr_log10, 0x3fefffffffffffff - w)), 1);
    }
    for (unsigned long long i = 0; i < n / 2000; i++) {
        search(mpfr_exp10, inside(), 1 << 20, 16, one);
        search(mpfr_exp10, (rng() & 0x800fffffffffffff) | (0x3e9 + rng() % 31) << 52, 1 << 20, 16,
               one);
    }
    return report("exp10", 10 * n);
}
