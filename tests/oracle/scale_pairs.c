// Generate exact cases for scaling an expansion. Input is two finite
// binary32 values. Their unevaluated sum covers at most 278 binary places.
// In MPFR, 320 bits therefore suffice to represent it without rounding.
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static float from_bits(uint32_t u) {
    float x;
    memcpy(&x, &u, 4);
    return x;
}
static uint32_t bits(float x) {
    uint32_t u;
    memcpy(&u, &x, 4);
    return u;
}

int main(void) {
    mpfr_t a, b, c;
    mpfr_inits2(320, a, b, c, (mpfr_ptr)0);
    const uint32_t fractions[] = {1, 2, 3, 0x7fffff, 0x7ffffe, 0x400000, 0x123456, 0};
    const int targets[] = {-25, -24, -23, -22, -20, -12, -4, -2, -1, 0,
                           1, 2, 127, 253, 254, 255, 256};
    for (unsigned e = 0; e < 255; ++e)
        for (unsigned j = 0; j < sizeof fractions / sizeof *fractions; ++j) {
            uint32_t m = (e << 23) | fractions[j];
            if (!m) continue;
            int bias = e ? (int)e : 9 - __builtin_clz(m);
            uint32_t small = bias > 25 ? (uint32_t)(bias - 25) << 23 : 1;
            uint32_t low[] = {0, 1, small, small >> 1, small + 1};
            for (unsigned i = 0; i < sizeof low / sizeof *low; ++i)
                for (uint32_t s = 0; s < 4; ++s) {
                    uint32_t x = m | ((s & 1u) << 31);
                    uint32_t y = low[i] | ((s >> 1) << 31);
                    if (low[i] > m) continue;
                    if (mpfr_set_flt(a, from_bits(x), MPFR_RNDN) ||
                        mpfr_set_flt(b, from_bits(y), MPFR_RNDN) ||
                        mpfr_add(a, a, b, MPFR_RNDN))
                        return 2;
                    for (unsigned t = 0; t < sizeof targets / sizeof *targets; ++t) {
                        int32_t k = targets[t] - bias;
                        if (mpfr_mul_2si(c, a, k, MPFR_RNDN)) return 2;
                        uint32_t record[] = {x, y, (uint32_t)k, bits(mpfr_get_flt(c, MPFR_RNDN))};
                        if (fwrite(record, 4, 4, stdout) != 4) return 2;
                    }
                }
        }
    mpfr_clears(a, b, c, (mpfr_ptr)0);
    return fflush(stdout) != 0;
}
