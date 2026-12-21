/* Hardware cross-checks for GridScale and the PinDelayed endpoints.
 * Use positive binary32 magnitudes. Generate exactly representable
 * binary64 inputs on quarter-ulp grids, including asymmetric binades.
 * Integer divisibility is computed from raw significand bits. */
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef NV_MXCSR
#include <immintrin.h>
#endif

#define CHECK(x)                                                                                   \
    do {                                                                                           \
        if (!(x)) {                                                                                \
            fprintf(stderr, "grid-scale failure line %d: %s\n", __LINE__, #x);                    \
            exit(2);                                                                               \
        }                                                                                          \
    } while (0)

static uint32_t bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static float value(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof f);
    return f;
}

static int divisible(uint32_t u, unsigned s) {
    unsigned e = u >> 23;
    if (u == 0 || e > s)
        return 1;
    uint32_t m = e ? (u & 0x7fffffu) | 0x800000u : u;
    unsigned k = s - (e ? e - 1 : 0);
    return k < 24 && !(m & ((1u << k) - 1));
}

static void boundaries(void) {
    unsigned hits = 0, miss = 0;
    static const unsigned mant[] = {0, 1, 2, 3, 7, 8, 0x200000, 0x400000, 0x7ffffd, 0x7ffffe};
    for (unsigned e = 0; e < 255; ++e) {
        for (unsigned j = 0; j < sizeof mant / sizeof *mant; ++j) {
            uint32_t u = (e << 23) | mant[j];
            double a = value(u), b = value(u + 1);
            for (unsigned t = 0; t <= 4; ++t) {
                double z = a + 0.25 * t * (b - a);
                volatile float orig = (float)z;
                uint32_t expect = u + (t > 2 || (t == 2 && (u & 1)));
                CHECK(bits(orig) == expect);
                for (unsigned s = 0; s <= 278; ++s) {
                    volatile float down = (float)ldexp(z, -(int)s);
                    int same = ldexp((double)down, (int)s) == orig;
                    CHECK(same == divisible(expect, s));
                    hits += same;
                    miss += !same;
                }
            }
        }
    }
    CHECK(hits && miss && hits + miss == 255 * 10 * 5 * 279);
    /* Dividing one factor and dividing an exact product differ even
     * when the rounded product meets the divisibility criterion. */
    volatile float x = value(1), y = 2.0f, half = 0.5f;
    volatile float wrong = x * half;
    CHECK(bits(wrong * y) == 0 && bits((x * y) * half) == 1);
    /* A non-integral input can round to an even grid count. */
    volatile double z = 0x1.8p-149;
    CHECK(bits((float)z) == 2 && bits((float)(z * 0.5)) == 1);
    printf("grid-scale restored=%u lost=%u\n", hits, miss);
}

/* One actual multiply, fused update from +0, and exit multiply.
 * Volatile boundaries prevent constant folding and excess precision. */
static volatile float least = 0x1p-34f, one = 1.0f;
static void endpoints(unsigned flags) {
    unsigned limit = flags ? 92 : 115;
    for (int s = 0; s <= 127; ++s) {
        float div = ldexpf(1.0f, -s), mul = ldexpf(1.0f, s);
#ifdef NV_MXCSR
        unsigned csr = _mm_getcsr();
        _mm_setcsr((csr & ~0x807fu) | flags);
#endif
        volatile float p = least * div;
        volatile float v = fmaf(one, p, 0.0f);
        volatile float r = v * mul;
#ifdef NV_MXCSR
        _mm_setcsr(csr);
#endif
        uint32_t term = s <= 92 ? (unsigned)(93 - s) << 23 : s <= 115 ? 1u << (115 - s) : 0;
        CHECK(bits(p) == ((flags & 0x8000u) && s > 92 ? 0 : term));
        CHECK(bits(v) == ((unsigned)s <= limit ? term : 0));
        CHECK(bits(r) == ((unsigned)s <= limit ? 0x2e800000u : 0));
    }
    printf("grid-scale flags=%04x last=%u\n", flags, limit);
}

int main(void) {
    CHECK(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53);
    CHECK(fegetround() == FE_TONEAREST);
    boundaries();
    endpoints(0);
#ifdef NV_MXCSR
    endpoints(0x0040);
    endpoints(0x8000);
    endpoints(0x8040);
#endif
    return 0;
}
