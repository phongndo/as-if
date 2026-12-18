#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "../tests/llvm/odd_oracle.h"
#include <immintrin.h>

typedef void row(const uint16_t *, const uint16_t *, const uint16_t *, uint16_t *, size_t);

static uint32_t next(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return *state = x;
}

void inputs(uint16_t *a, uint16_t *b, uint16_t *c, uint16_t *expected,
            size_t n, unsigned seed, int bf, int mode) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) abort();
    uint32_t state = 0xb9712c91 ^ seed;
    unsigned one = bf ? 0x3f80 : 0x3c00, unit = bf ? 128 : 1024;
    for (size_t i = 0; i < n; ++i) {
        uint32_t x = next(&state), y = next(&state), z = next(&state);
        a[i] = (x & 0x8000) | (one - unit + x % (2 * unit));
        b[i] = (y & 0x8000) | (one + y % unit);
        c[i] = (z & 0x8000) | (one - unit + z % (2 * unit));
        if (mode == 1 && (x >> 25) == 0) {
            a[i] = bf ? 0x3fc0 : 0x6e00;
            b[i] = one + 3;
            c[i] = bf ? 0x1780 : 0x0400;
        }
        if (mode == 2) {
            a[i] = x & (0x8000 | (unit - 1));
            c[i] = z & (0x8000 | (unit - 1));
        }
        expected[i] = exact_fma(bf, a[i], b[i], c[i]);
    }
}

uint64_t measure(row *fn, const uint16_t *a, const uint16_t *b, const uint16_t *c,
                 uint16_t *d, size_t n, size_t reps) {
    uint64_t start = ns();
    for (size_t i = 0; i < reps; ++i) fn(a, b, c, d, n);
    return ns() - start;
}
