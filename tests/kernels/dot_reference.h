#ifndef AS_IF_DOT_REFERENCE_H
#define AS_IF_DOT_REFERENCE_H
#include <immintrin.h>
#include <stddef.h>
#include <stdint.h>

#define TARGET __attribute__((target("avx512f,avx512dq,avx512bf16"), noinline))

/* Two separate accumulator chains. Store the vectors to memory and add
 * scalars in the order of the pinned dot. Lock down NaN priorities. */
static float reduce(float *x) {
    for (size_t d = 8; d; d /= 2)
        for (size_t i = 0; i < d; ++i)
            __asm__ volatile ("addss %1,%0" : "+x"(x[i]) : "x"(x[i+d]));
    return x[0];
}

static TARGET float reference(const unsigned char *a, const unsigned char *b, size_t k) {
    double sum = 0;
    for (unsigned p = 0; p < 2; ++p) {
        __m512 v = _mm512_setzero_ps();
        for (size_t i = 64*p; i < 2*k; i += 128) {
            __m512i x = _mm512_loadu_si512(a+i);
            __m512i y = _mm512_loadu_si512(b+i);
            __asm__ volatile ("vdpbf16ps %2,%1,%0" : "+v"(v) : "v"(x), "v"(y));
        }
        float row[16];
        _mm512_storeu_ps(row, v);
        double r = reduce(row);
        __asm__ volatile ("addsd %1,%0" : "+x"(sum) : "x"(r));
    }
    return (float)sum;
}

static uint16_t input(unsigned kind, size_t i) {
    static uint32_t rng = 0x87d91283;
    rng = rng * 1664525u + 1013904223u;
    uint16_t r = (uint16_t)(rng >> 16);
    switch (kind) {
    case 0: return (r & 0x83ff) | 0x3c00;
    case 1: return r;
    case 2: return (r & 0x80ff) | ((i % 32 < 2) ? 0x7f80 : 0);
    case 3: return (r & 0x807f) | ((i & 32) ? 0x1f80 : 0x2000);
    case 4: return (uint16_t)(i * 197 + 17);
    default: return i % 67 == 0 ? 0xbf80 : 0x3f80;
    }
}
#endif
