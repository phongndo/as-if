// defect: ey < -7 => ey < -5
// defect: minus != 0 ? -left : left => left
// defect: if (a == 1) return z.m == 1; =>
// defect: n > 16 => n > 14
// defect: r > 3 => r > 2
// defect: return rest == 0; => return rest == 0 || n > 1;
// defect: c + (c & 1) => c
// defect: 2 * p.m + 1, p.e - 1 => 2 * p.m + 1, p.e
// defect: y.e > 0 ? y.m << y.e : y.m => y.m
// defect: return c + above => return c + 1 - above
// undefined [passing zero to __builtin_ctz()]: __builtin_ctzll(y.m) => __builtin_ctzll(y.m >> 24)
// undefined [is too large for 64-bit type]: if (y.e > 40) return c; =>
/* The slow path of powf against MPFR: x^y from the code of its value rounded toward zero. The pairs
 * are random, next to a midpoint, and every pair whose power is a midpoint or has few bits. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/powf_near.h"

static mpfr_t bx, by, bv;
static unsigned long long ties;

/* The value in bv, and whether it lies between two codes. */
static int power(uint32_t x, uint32_t y, int *inexact) {
    mpfr_set_flt(bx, U2F(x), MPFR_RNDN);
    mpfr_set_flt(by, U2F(y), MPFR_RNDN);
    *inexact = mpfr_pow(bv, bx, by, MPFR_RNDZ);
    if (!mpfr_number_p(bv)) return 0;
    return mpfr_cmp_ui_2exp(bv, 1, 128) < 0 && mpfr_cmp_ui_2exp(bv, 1, -160) > 0;
}

static void one(uint32_t x, uint32_t y) {
    int inexact;
    float ay = fabsf(U2F(y));
    /* These the caller settles. */
    if (x == 0 || x >= 0x7f800000 || x == 0x3f800000 || !(ay > 0) || !(ay < 0x1p63f)) return;
    if (!power(x, y, &inexact)) return;
    uint32_t c = F2U(mpfr_get_flt(bv, MPFR_RNDZ));
    uint32_t want = F2U(to_float(bv, inexact));
    note32("powf_near", (uint32_t[]){x, y}, 2);
    /* A tie that the test for ties misses would run forever. */
    asif_m64_binary p = asif_m64_split32(c);
    asif_m64_binary z = {2 * p.m + 1, p.e - 1};
    uint32_t tie = !inexact && mpfr_cmp_ui_2exp(bv, 2 * p.m + 1, p.e - 1) == 0;
    asif_m64_binary n = asif_m64_split32(y & 0x7fffffff);
    uint32_t found = asif_m64_powf_tie(asif_m64_split32(x), y >> 31, n, z);
    ties += tie;
    if (found != tie) {
        compare32("powf_tie", found, tie, (uint32_t[]){x, y}, 2);
        return;
    }
    compare32("powf_near", asif_m64_powf_near(c, x, y), want, (uint32_t[]){x, y}, 2);
    /* It must return for a wrong c too, which another rounding mode can give. */
    if (tested % 16 != 0) return;
    c = (uint32_t)(rng() % 0x7f800000);
    note32("powf_near", (uint32_t[]){x, y, c}, 3);
    compare32("powf_near", (asif_m64_powf_near(c, x, y) - c) & ~1u, 0, (uint32_t[]){x, y, c}, 3);
}

static void both(float x, float y) {
    if (!(x > 0) || !isfinite(x)) return;
    one(F2U(x), F2U(y));
    one(F2U(x), F2U(-y));
}

/* x = g^(2^r) * 2^b and y = n / 2^r, for all odd g^n below 2^26. */
static void few_bits(void) {
    for (int r = 0; r < 9; r++)
        for (uint64_t g = 1; g < 1u << 24; g += 2) {
            uint64_t a = g;
            for (int i = 0; i < r && a < 1u << 24; i++) a = a * a;
            if (a >= 1u << 24) break;
            uint64_t p = 1;
            for (int n = 1; n < 400; n++) {
                if (g > 1) p *= g;
                if (p >= 1u << 26 || (n > 64 && g > 1)) break;
                if (r > 0 && n % 2 == 0) continue;
                if (g > 5000 && rng() % 512) continue;
                for (int b = -149; b < 128; b++) {
                    if (b % (1 << r) && rng() % 64) continue;
                    if (g > 40 && rng() % 32) continue;
                    both(ldexpf((float)a, b), ldexpf((float)n, -r));
                }
            }
        }
}

/* An odd a and y = n / 2^r with a^y between 2^24 and 2^25, and then x = a * 2^(j * 2^r). The powers
 * of two agree with those of a midpoint, so that only the comparison of the powers is left. */
static void same_exponent(void) {
    for (int r = 1; r < 4; r++)
        for (int n = 1; n < 18; n += 2) {
            double lo = exp2(24.0 * (1 << r) / n), hi = exp2(25.0 * (1 << r) / n);
            for (int i = 0; i < 2000 && lo < 0x1p24; i++) {
                double a = lo + (hi - lo) * (double)(rng() >> 11) * 0x1p-53;
                uint32_t odd = (uint32_t)a | 1;
                if (odd >= 1u << 24) continue;
                int j = (int)(rng() % 9) - 4;
                both(ldexpf((float)odd, j * (1 << r)), ldexpf((float)n, -r));
            }
        }
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 200000);
    mpfr_inits2(PRECISION, bx, by, bv, (mpfr_ptr)0);
    for (size_t i = 0; i < COUNT(EDGES32); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES32); j++)
            one(EDGES32[i], EDGES32[j / 2] | (uint32_t)(j & 1) << 31);
    few_bits();
    same_exponent();
    /* The guess stays for the largest y. */
    note32("powf_near", (uint32_t[]){0x3f800001, 0x7f7fffff}, 2);
    uint32_t kept = asif_m64_powf_near(5, 0x3f800001, 0x7f7fffff);
    compare32("powf_near", kept, 5, (uint32_t[]){0x3f800001, 0x7f7fffff}, 2);
    for (unsigned long long i = 0; i < n && wrong < 1000; i++) {
        uint64_t s = rng();
        uint32_t x = (uint32_t)(rng() % 0x7f800000);
        if (s & 1) x = 0x3f800000 + (uint32_t)(s >> 8 & 0xffff) - 0x8000;
        /* A value in the range, and y as the neighbor of a power that gives it. */
        double v = ((double)(s >> 11 & 0xffffff) * 0x1p-24 * 280 - 151) * 0.6931471805599453;
        float y = (float)(v / log((double)U2F(x)));
        one(x, F2U(y));
        /* A midpoint, and x as the neighbor of a root of it. */
        uint32_t c = (uint32_t)(rng() % 0x7f7fffff);
        double z = ((double)U2F(c) + (double)U2F(c + 1)) / 2;
        float w = s & 2 ? (float)(1 + (s >> 40) % 40) / (float)(1u << (s >> 50) % 4) : y;
        both((float)exp(log(z) / w), w);
    }
    mpfr_clears(bx, by, bv, (mpfr_ptr)0);
    printf("powf_near: %llu ties\n", ties);
    return report("powf_near", wrong || ties < 1000 ? 0 : n);
}
