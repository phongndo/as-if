// Time rows of integer-valued floating-point reductions. The loops are those of
// tests/kernels/exact_reduce_cases.c, built by each compiler with and without
// the pass. Each row's result is stored.
#include <stdint.h>
#include <string.h>

#include "clock.h"

typedef double Loop(const uint8_t *, const uint8_t *, uint32_t, double);
#define LOOPS(X) X(sum_d) X(from) X(square_d) X(square_f) X(square_i) X(power) \
    X(words) X(dot_i) X(count_d) X(absolute) X(cosine) X(moments)
#define ARMS(f, t) f##_stock_##t, f##_exact_##t, f##_gcc_##t
#define DECLARE(f) Loop ARMS(f, v1), ARMS(f, v3), ARMS(f, v5);
LOOPS(DECLARE)
Loop square_i_hand_v5, dot_i_hand_v5;
#define ROW(f) {#f, {{ARMS(f, v1)}, {ARMS(f, v3)}, {ARMS(f, v5)}}},
static const struct { const char *name; Loop *arm[3][3]; } loops[] = {LOOPS(ROW)};

static uint32_t next(uint32_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 17;
    return *s ^= *s << 5;
}

// kind 0: whole bytes. kind 1: signed values up to 24, like quantized unit
// vectors of a few dozen to a thousand components.
void reduce_inputs(uint8_t *p, size_t n, int kind, uint32_t seed) {
    seed |= 1;
    for (size_t i = 0; i < n; ++i) {
        uint32_t r = next(&seed) >> 9;
        p[i] = kind ? (uint8_t)(r % 9 + (r >> 8) % 9 + (r >> 16) % 9 + (r >> 4) % 9 + (r >> 12) % 9
                                + (r >> 2) % 9 - 24) : (uint8_t)r;
    }
}

// arm 0 stock, 1 exact, 2 gcc, 3 hand. Returns 0 for an unknown loop.
uint64_t reduce_measure(const char *name, int target, int arm, const uint8_t *a, const uint8_t *b,
                        uint32_t n, uint32_t rows, double z, double *out, size_t reps) {
    Loop *f = 0;
    if (arm == 3)
        f = !strcmp(name, "square_i") ? square_i_hand_v5 : !strcmp(name, "dot_i") ? dot_i_hand_v5 : 0;
    else
        for (size_t i = 0; i < sizeof loops / sizeof *loops; ++i)
            if (!strcmp(name, loops[i].name)) f = loops[i].arm[target][arm];
    if (!f) return 0;
    uint64_t begin = ns();
    for (size_t r = 0; r < reps; ++r)
        for (uint32_t k = 0; k < rows; ++k) out[k] = f(a + (size_t)k * n, b + (size_t)k * n, n, z);
    return ns() - begin;
}
