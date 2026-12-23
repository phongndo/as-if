// Times nests of tests/kernels/row_nest_cases.c in every build. See row-nest-plan.md.
#include <stdint.h>
#include <string.h>

#include "clock.h"

typedef double Nest(const void *, const void *, const void *, void *, long, long, long, double);
#define NESTS(X, t, b)                                                                          \
    X(gemv, t, b) X(llama, t, b) X(gemvd, t, b) X(l2, t, b) X(nearest, t, b) X(bias, t, b)      \
    X(mixed, t, b) X(fir, t, b) X(col, t, b) X(product, t, b) X(horner, t, b)               \
    X(ema, t, b) X(back, t, b) X(two, t, b) X(counted, t, b) X(fnv, t, b) X(pearson, t, b)      \
    X(clampsum, t, b)
#define BUILDS(X, t) NESTS(X, t, stock) NESTS(X, t, pass) NESTS(X, t, ordered) NESTS(X, t, gcc)
#define ALL(X) BUILDS(X, v1) BUILDS(X, v3) BUILDS(X, v5)
#define DECLARE(f, t, b) Nest f##_##b##_##t;
ALL(DECLARE)
static const struct { const char *name; Nest *call; } table[] = {
#define ENTRY(f, t, b) {#f "-" #b "-" #t, f##_##b##_##t},
    ALL(ENTRY)
};

static uint64_t next(uint64_t *state) {
    uint64_t x = *state += 0x9e3779b97f4a7c15;
    x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9;
    x = (x ^ x >> 27) * 0x94d049bb133111eb;
    return x ^ x >> 31;
}

// kind 4: float in [-1, 1), 8: double in [-1, 1), 0: any bytes
void rownest_inputs(void *p, size_t bytes, int kind, uint64_t seed) {
    for (size_t i = 0; i < bytes / 8; i++) {
        uint64_t u = next(&seed);
        if (kind == 4) {
            ((float *)p)[2 * i] = (float)(int32_t)u * 0x1p-31f;
            ((float *)p)[2 * i + 1] = (float)(int32_t)(u >> 32) * 0x1p-31f;
        } else if (kind == 8) {
            ((double *)p)[i] = (double)(int64_t)u * 0x1p-63;
        } else {
            ((uint64_t *)p)[i] = u;
        }
    }
}

// The output is y with `bytes` bytes, and then the return value.
uint64_t rownest_measure(const char *name, const void *a, const void *b, const void *c, void *y,
                         size_t bytes, long m, long n, long k, uint64_t reps) {
    Nest *call = 0;
    for (size_t i = 0; i < sizeof table / sizeof *table; i++)
        if (!strcmp(name, table[i].name)) call = table[i].call;
    if (!call) return 0;
    double value = 0;
    uint64_t begin = ns();
    for (uint64_t r = 0; r < reps; r++) {
        value = call(a, b, c, y, m, n, k, 0.5);
        __asm__ volatile("" : : "r"(y) : "memory");
    }
    uint64_t time = ns() - begin;
    memcpy((char *)y + bytes, &value, 8);
    return time;
}
