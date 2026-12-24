// defect: ey < -10 => ey < -4
// defect: ey < -10 => ey < -9
// defect: ey > 10 => ey > 2
// defect: minus != 0 ? -left : left => left
// defect: if (a == 1) return z.m == 1; =>
// defect: n > 34 => n > 33
// defect: r > 5 => r > 3
// defect: return rest == 0; => return rest == 0 || n > 1;
// defect: rest |= u[i] ^ w[i] => rest |= i < 1 ? 0 : u[i] ^ w[i]
// defect: c + (c & 1) => c
// defect: 2 * p.m + 1, p.e - 1 => 2 * p.m + 1, p.e
// defect: y.e > 0 ? y.m << y.e : y.m => y.m
// defect: return c + above => return c + 1 - above
// undefined [signed integer overflow]: if (n > 1075) return 0; =>
// undefined [passing zero to __builtin_ctz()]: __builtin_ctzll(y.m) => __builtin_ctzll(y.m >> 53)
/* The slow path of pow against MPFR: x^y from the code of its value rounded toward zero. The pairs
 * are random, next to a midpoint, and pairs whose power is a midpoint or has few bits. */
#include "tests/kernels/math64/check.h"
#include "kernels/math64/pow_near.h"

static mpfr_t bx, by, bv;
static unsigned long long ties, least;

static void one(uint64_t x, uint64_t y) {
    double ay = fabs(U2D(y));
    /* These the caller settles. */
    if (x == 0 || x >= 0x7ff0000000000000 || x == 0x3ff0000000000000) return;
    if (!(ay >= 0x1p-64) || !(ay < 0x1p64)) return;
    mpfr_set_d(bx, U2D(x), MPFR_RNDN);
    mpfr_set_d(by, U2D(y), MPFR_RNDN);
    int inexact = mpfr_pow(bv, bx, by, MPFR_RNDZ);
    if (!mpfr_number_p(bv) || mpfr_zero_p(bv)) return;
    if (mpfr_cmp_ui_2exp(bv, 1, 1024) >= 0 || mpfr_cmp_ui_2exp(bv, 1, -1100) < 0) return;
    uint64_t c = D2U(mpfr_get_d(bv, MPFR_RNDZ));
    uint64_t want = D2U(to_double(bv, inexact));
    note("pow_near", (uint64_t[]){x, y}, 2);
    /* A tie that the test for ties misses would run forever. */
    asif_m64_binary p = asif_m64_split64(c);
    asif_m64_binary z = {2 * p.m + 1, p.e - 1};
    uint32_t tie = !inexact && mpfr_cmp_ui_2exp(bv, 2 * p.m + 1, p.e - 1) == 0;
    asif_m64_binary n = asif_m64_split64(y & 0x7fffffffffffffff);
    uint32_t found = asif_m64_pow_tie(asif_m64_split64(x), (uint32_t)(y >> 63), n, z);
    ties += tie;
    least += tie && c == 0;
    if (found != tie) {
        compare64("pow_tie", found, tie, (uint64_t[]){x, y}, 2);
        return;
    }
    compare64("pow_near", asif_m64_pow_near(c, x, y), want, (uint64_t[]){x, y}, 2);
}

static void both(double x, double y) {
    if (!(x > 0) || !isfinite(x)) return;
    one(D2U(x), D2U(y));
    one(D2U(x), D2U(-y));
}

/* x = g^(2^r) * 2^b and y = n / 2^r, for odd g^n below 2^55. */
static void few_bits(void) {
    for (int r = 0; r < 7; r++)
        for (uint64_t g = 3; g < 1ull << 53; g += g < 2000 ? 2 : 2 * (rng() % (g / 8))) {
            unsigned __int128 a = g;
            for (int i = 0; i < r && a < 1ull << 53; i++) a = a * a;
            if (a >= 1ull << 53) break;
            unsigned __int128 p = 1;
            for (int n = 1; n < 40; n++) {
                p *= g;
                if (p >= 1ull << 55) break;
                if (r > 0 && n % 2 == 0) continue;
                for (int i = 0; i < (g < 50 ? 60 : 4); i++) {
                    int b = (int)(rng() % 2098) - 1074;
                    if (i % 8) b = b / n / (1 << r) * (1 << r);
                    both(ldexp((double)(uint64_t)a, b), ldexp((double)n, -r));
                }
            }
        }
}

/* Powers of two, with 2^-1075 among them. */
static void powers_of_two(void) {
    for (int b = -1074; b < 1024; b++)
        for (int r = 0; r < 12; r++) {
            if (b == 0) continue;
            both(ldexp(1.0, b), ldexp((double)(1 + 2 * (rng() % 600)), -r));
            for (int d = 1; d <= 1075; d++)
                if (1075 % d == 0) both(ldexp(1.0, b), ldexp((double)d, -r));
        }
}

/* An odd a and y = n / 2^r with a^y between 2^53 and 2^54, and then x = a * 2^(j * 2^r). The powers
 * of two agree with those of a midpoint, so that only the comparison of the powers is left. */
static void same_exponent(void) {
    for (int r = 1; r < 6; r++)
        for (int n = 1; n < 36; n += 2) {
            double lo = exp2(53.0 * (1 << r) / n), hi = exp2(54.0 * (1 << r) / n);
            for (int i = 0; i < 2000 && lo < 0x1p53; i++) {
                double v = lo + (hi - lo) * (double)(rng() >> 11) * 0x1p-53;
                if (v >= 0x1p53) continue;
                int j = (int)(rng() % 9) - 4;
                both(ldexp((double)((uint64_t)v | 1), j * (1 << r)), ldexp((double)n, -r));
            }
        }
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 60000);
    mpfr_inits2(PRECISION, bx, by, bv, (mpfr_ptr)0);
    for (size_t i = 0; i < COUNT(EDGES64); i++)
        for (size_t j = 0; j < 2 * COUNT(EDGES64); j++)
            one(EDGES64[i], EDGES64[j / 2] | (uint64_t)(j & 1) << 63);
    few_bits();
    powers_of_two();
    same_exponent();
    for (unsigned long long i = 0; i < n && wrong < 1000; i++) {
        uint64_t s = rng();
        uint64_t x = rng() % 0x7ff0000000000000;
        if (s & 1) x = 0x3ff0000000000000 + (rng() >> 12 >> s % 52) - (rng() >> 12 >> s % 52);
        /* A value in the range, and y as the neighbor of a power that gives it. */
        double v = ((double)(s >> 11) * 0x1p-53 * 2098 - 1074) * 0.6931471805599453;
        double y = v / log(U2D(x));
        one(x, D2U(y));
        /* A midpoint, and x as the neighbor of a root of it. */
        uint64_t c = rng() % 0x7fefffffffffffff;
        double w = s & 2 ? (double)(1 + (s >> 40) % 80) / (double)(1u << (s >> 50) % 6) : y;
        mpfr_set_d(bv, U2D(c), MPFR_RNDN);
        mpfr_nextabove(bv);
        mpfr_set_d(by, U2D(c + 1), MPFR_RNDN);
        mpfr_add(bv, bv, by, MPFR_RNDN);
        mpfr_div_2ui(bv, bv, 1, MPFR_RNDN);
        mpfr_log(bv, bv, MPFR_RNDN);
        mpfr_div_d(bv, bv, w, MPFR_RNDN);
        mpfr_exp(bv, bv, MPFR_RNDN);
        both(mpfr_get_d(bv, MPFR_RNDN), w);
    }
    mpfr_clears(bx, by, bv, (mpfr_ptr)0);
    printf("pow_near: %llu ties, %llu at half of the least number\n", ties, least);
    return report("pow_near", wrong || ties < 1000 || least < 20 ? 0 : n);
}
