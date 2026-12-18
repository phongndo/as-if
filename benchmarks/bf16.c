#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "../experiments/bf16/packed.h"
#include "../tests/kernels/vectors.h"

/* Reproducible patterns, not a sample of model traffic. */
void inputs(uint32_t *src, uint16_t *oracle, size_t n, unsigned seed, unsigned kind) {
    uint32_t x = seed;
    for (size_t i = 0; i < n; ++i) {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        uint32_t value = (x & 0x807fffff) | ((116 + (x >> 24) % 16) << 23);
        if (kind == 1 && (i % 3 == 0)) value = x & 0x80000000;
        if (kind == 2) value = x;
        if (kind == 3 && (i == n-4 || i == n-3 || i == n-1)) value = 0x10000;
        src[i] = value;
        oracle[i] = (uint16_t)expected_bf16(value);
    }
}

extern void repeat_rows(void *fn, const void *src, void *dst, size_t n, size_t reps);

uint64_t measure(void *fn, const uint32_t *src, uint16_t *dst, size_t n, size_t reps) {
    uint64_t start = ns();
    repeat_rows(fn, src, dst, n, reps);
    return ns() - start;
}
