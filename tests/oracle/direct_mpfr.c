/* Independently replay the filtered direct inverse-root seed search.
 * Scan every reduced input instead of generating candidates. MPFR chooses the exact
 * target word and rounds each complete FMA. No reference to the integer
 * rounding emulator, candidate, hardware seed or fixed exception list.
 * Only normal results and exact zeros arise in this reduced graph.
 */
#include <inttypes.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __uint128_t U;
enum { N = 1 << 23, M = 2 * N, P = 2 * M, B = 5043 };
#define RN MPFR_RNDN

static void require(int condition, const char *label) {
    if (!condition) {
        fprintf(stderr, "direct MPFR: %s\n", label);
        exit(1);
    }
}
static uint32_t word(mpfr_srcptr v) {
    float val = mpfr_get_flt(v, RN);
    uint32_t u;
    memcpy(&u, &val, sizeof u);
    require(mpfr_cmp_d(v, val) == 0, "lost MPFR bits");
    return u;
}

// X=P*x, G=P*g. Check the seed against the *real* reciprocal sqrt.
static int within(uint32_t X, uint32_t G, int b) {
    U prod = (U)G * G * X;
    return (U)(M - b) * (M - b) * 4 * P <= prod && prod <= (U)(M + b) * (M + b) * 4 * P;
}

static uint64_t seeds, failures;
static void search(mpfr_srcptr x, uint32_t X, uint32_t q) {
    mpfr_t g, h, half, a, d, y, s, e, t, r, u, z;
    mpfr_inits2(24, g, h, half, a, d, y, s, e, t, r, u, z, (mpfr_ptr)0);
    mpfr_set_d(half, .5, RN);
    mpfr_neg(h, x, RN);
    mpfr_div_2ui(h, h, 1, RN);
    // |g-q| <= (B+.5)/M. The least step here is 1/P, including
    // a crossing below 1/2. Walk *encodings* including both endpoints.
    for (uint32_t i = q - 2 * B - 1; i <= q + 2 * B + 1; ++i) {
        float f;
        memcpy(&f, &i, sizeof i);
        uint32_t G = (uint32_t)(P * f);
        if (!within(X, G, B))
            continue;
        ++seeds;
        require(mpfr_set_flt(g, f, RN) == 0, "bad seed encoding");
        mpfr_sqr(a, g, RN);
        mpfr_fma(d, h, a, half, RN);
        mpfr_fma(y, g, d, g, RN);
        require(within(X, (uint32_t)(P * mpfr_get_flt(y, RN)), 4), "first step bound");
        mpfr_sqr(s, y, RN);
        require(mpfr_fms(e, y, y, s, RN) == 0, "inexact residual");
        mpfr_fma(t, h, s, half, RN);
        mpfr_fma(r, h, e, t, RN);
        mpfr_fma(u, r, r, r, MPFR_RNDU);
        mpfr_fma(z, y, u, y, RN);
        if (word(z) != q) {
            if (++failures <= 10)
                printf("x=%08x g=%08x y=%08x z=%08x q=%08x\n", word(x), i, word(y), word(z), q);
            require(!within(X, G, B - 1) && word(x) == 0x3fed3230 && i == 0x3f3c0050 &&
                        word(y) == 0x3f3c0ec6 && word(z) == 0x3f3c0ec8 && q == 0x3f3c0ec9,
                    "unexpected failing path");
        }
    }
    mpfr_clears(g, h, half, a, d, y, s, e, t, r, u, z, (mpfr_ptr)0);
}

int main(void) {
    _Static_assert(sizeof(float) == 4, "binary32");
    mpfr_t x, target;
    mpfr_inits2(24, x, target, (mpfr_ptr)0);
    unsigned hard = 0, checked = 0;
    U one = (U)1 << 73;
    U min = one;
    uint32_t closest = 0;
    for (uint32_t i = 0x3f800000; i < 0x40800000; ++i) {
        float f;
        memcpy(&f, &i, sizeof i);
        require(mpfr_set_flt(x, f, RN) == 0, "bad input");
        mpfr_rec_sqrt(target, x, RN);
        uint32_t j = (uint32_t)(M * mpfr_get_flt(target, RN));
        uint32_t A = (uint32_t)(N * f);
        // At 1 use only the midpoint below, at .5 only the one above.
        require(N <= j && j <= M && N <= A && A < 4 * N, "wrong encoding");
        U low = j == N ? 0 : (U)A * (2 * j - 1) * (2 * j - 1);
        U high = j == M ? 2 * one : (U)A * (2 * j + 1) * (2 * j + 1);
        require(low < one && one < high, "MPFR midpoint disagreement");
        U gap = one - low < high - one ? one - low : high - one;
        if (gap < min) {
            min = gap;
            closest = i;
        }
        if (gap < (U)150 * M) {
            ++hard;
            search(x, 4 * A, word(target));
        }
        ++checked;
    }
    mpfr_clears(x, target, (mpfr_ptr)0);
    mpfr_free_cache();
    printf("MPFR inputs=%u min=%" PRIu64 "*2^-73 x=%08x hard=%u seeds=%" PRIu64 " failures=%" PRIu64
           "\n",
           checked, (uint64_t)min, closest, hard, seeds, failures);
    return checked != M || hard != 51 || failures != 1 || seeds != 380427 ||
           min != 5034742 || closest != 0x403a18e3;
}
