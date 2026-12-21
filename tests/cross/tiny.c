// Independent of the split-word implementation. Compare the scalar
// polynomial, one exact product with the Lean coefficient, and a
// binary64 pi product. Emit positive sine words in increasing input order.
#include "math_core_cr.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>

static uint32_t exact(uint32_t x) {
    unsigned e = x >> 23;
    unsigned m = (x & 0x7fffffu) | (e ? 0x800000u : 0);
    __uint128_t p = (__uint128_t)m * UINT64_C(0x1921fb54442d);
    unsigned s = 0;
    while (p >= ((__uint128_t)1 << (67+s))) ++s;
    __uint128_t k = p >> (43+s);
    __uint128_t r = p - (k << (43+s)), half = (__uint128_t)1 << (42+s);
    if (r > half || (r == half && (k & 1))) ++k;
    return ((e ? e-1 : 0) + s) * 0x800000u + (uint32_t)k;
}

int main(void) {
    enum { limit = 0x33fc1538, chunk = 1<<16 };
    static uint32_t out[chunk];
    volatile uint32_t min_subnormal = 1;
    if (fegetround() != FE_TONEAREST || asif_mc_f2u(asif_mc_u2f(min_subnormal) * 3.0f) != 3)
        return 2;
    for (uint32_t i = 0; i <= limit; ++i) {
        float x = asif_mc_u2f(i);
        uint32_t w = asif_mc_f2u(as_if_sinpif_cr(x));
        uint32_t c = asif_mc_f2u(as_if_cospif_cr(x));
        uint32_t a = exact(i);
        uint32_t b = asif_mc_f2u((float)((double)x * 0x1.921fb54442d18p+1));
        if (c != 0x3f800000u || a != b ||
            (i == limit ? (w != 0x34c5fc45u || a != 0x34c5fc46u) : w != a)) {
            fprintf(stderr, "x=%08x sin=%08x cos=%08x exact=%08x via64=%08x\n",
                    i, w, c, a, b);
            return 1;
        }
        unsigned index = i % chunk;
        out[index] = w;
        if ((index == chunk-1 || i == limit) &&
            fwrite(out, sizeof(*out), index+1, stdout) != index+1) return 2;
    }
    return fflush(stdout) != 0;
}
