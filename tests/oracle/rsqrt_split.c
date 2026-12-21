/* Replay the CLM-018 midpoint test from 75a79f76, separately from
 * candidate selection. Scaling by 2^50 makes every midpoint square
 * an exact integer. Two adjacent binary32 inputs straddle its inverse.
 */
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

enum { N = 1 << 23 };

static uint32_t word(float f) {
    uint32_t x;
    memcpy(&x, &f, 4);
    return x;
}

static void check(int ok, uint32_t j, const char *label) {
    if (!ok) {
        fprintf(stderr, "rsqrt split j=%08x %s\n", j, label);
        exit(1);
    }
}

int main(void) {
    _Static_assert(FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 && sizeof(float) == 4, "IEEE formats");
    if (fegetround() != FE_TONEAREST)
        return 2;
    unsigned low = 0, tested = 0;
    const __uint128_t one = (__uint128_t)1 << 73;
    for (uint32_t j = N; j < 2 * N; ++j) {
        float y = j * 0x1p-24f, h = 0x1p-25f;
        float sh = y * y, sl = fmaf(y, y, -sh), c = 2 * y * h;
        float th = sh + c, tl = ((sh - th) + c) + sl + h * h;

        uint64_t w = (uint64_t)(2 * j + 1) * (2 * j + 1);
        // Terms are integral in units of 2^-50. Their sum has <=51 bits.
        double hi = (double)th * 0x1p50, lo = (double)tl * 0x1p50;
        check(hi == trunc(hi) && lo == trunc(lo) && hi <= 0x1p50 && fabs(lo) < 0x1p27, j, "grid");
        double err = (hi + lo) - (double)w;
        check(err == 0 || err == -1, j, "split magnitude");
        if (err == -1 && low == 0)
            check(j == N + 2048 && word(th) == 0x3e801001 && word(tl) == 0x32801000, j,
                  "first miss");
        low += err == -1;

        // x=A*2^-23, with only even A allowed at and above x=2.
        uint32_t a = (uint32_t)(one / w);
        uint32_t step = a < 2 * N ? 1 : 2;
        for (uint32_t i = 0; i < 2; ++i) {
            uint32_t b = a - a % step + i * step;
            __uint128_t p = (__uint128_t)b * w;
            check(b >= N && b < 4 * N && (i ? p > one : p < one), j, "input bracket");
            float x = b * 0x1p-23f;
            float mh = x * th, ml = fmaf(x, tl, fmaf(x, th, -mh));
            float rm = (mh - 1) + ml;
            check(i ? rm > 0 : rm < 0, j, "residual sign");
            ++tested;
        }
    }
    check(low == 3190221 && tested == 2 * N, 2 * N, "partial coverage");
    printf("midpoint squares=%u low=%u adjacent signs=%u wrong=0\n", N, low, tested);
    return 0;
}
