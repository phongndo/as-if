#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include <immintrin.h>
#include <string.h>

typedef void (*Function)(const float *, float *, size_t);

uint64_t measure(Function f, const float *x, float *out, size_t n, size_t reps) {
    uint64_t start = ns();
    for (size_t i = 0; i < reps; ++i)
        f(x, out, n);
    return ns() - start;
}

void inputs(float *x, size_t n, unsigned seed, int variant) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80)
        abort();
    uint64_t state = UINT64_C(0xa0761d6478bd642f) ^ seed;
    for (size_t i = 0; i < n; ++i) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        uint32_t e = variant == 1 ? 25 + state % 230 : 125 + (state & 3);
        uint32_t w = (e << 23) | (uint32_t)(state >> 41);
        if ((variant == 2 && (state & 0x7f00) == 0) || (variant == 3 && !(i % 16)))
            w = 0;
        if ((variant == 4 || (variant == 5 && i < 3 * (n / 4))) && (state & 128))
            w |= UINT32_C(1) << 31;
        if (variant == 6 || (variant == 7 && !(state & 0x3ff00)) ||
            (variant == 8 && !(state & 0xf00)) || (variant == 9 && i < n / 16) ||
            (variant == 10 && i % 8 == 0)) {
            w &= 0x7fffff;
            if (w == 0)
                w = 1;
        }
        memcpy(x + i, &w, 4);
    }
}
