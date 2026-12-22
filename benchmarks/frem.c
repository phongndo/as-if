// Time the fmod loops of tests/kernels/frem_loops.c over rows of n elements.
#include <stdint.h>
#include <string.h>

#include "clock.h"

typedef void Loop(void *restrict, const void *restrict, const void *restrict, size_t);
#define ARMS(f) {f##_stock, f##_pass, f##_sleef, f##_gcc}
#define DECLARE(f) Loop f##_stock, f##_pass, f##_sleef, f##_gcc;
#define EACH(X) X(take_two) X(take_one) X(take_wrap) X(keep_chain)
#define LEVELS(X, f) X(f##_f32_v1) X(f##_f64_v1) X(f##_f32_v3) X(f##_f64_v3) X(f##_f32_v5) X(f##_f64_v5)
#define ALL(f) LEVELS(DECLARE, f)
EACH(ALL)
#define ROW(f) {#f, {{ARMS(f##_f32_v1), ARMS(f##_f64_v1)}, {ARMS(f##_f32_v3), ARMS(f##_f64_v3)}, {ARMS(f##_f32_v5), ARMS(f##_f64_v5)}}},
static const struct { const char *name; Loop *arm[3][2][4]; } loops[] = {EACH(ROW)};

static uint64_t next(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    return *s ^= *s << 17;
}

// Dividends of either sign, and divisors from 100 to 611. Kinds: 0 quotients up to
// 10, 1 below the divisor, 2 quotients up to 2^20, 3 up to 2^45, 4 up to 2^70,
// 5 as 0 with one in 16 as 4, 6 as 0 with one in 16 invalid: a NaN dividend or a
// divisor of zero.
void frem_inputs(void *x, void *d, size_t n, int wide, int kind, uint64_t seed) {
    seed |= 1;
    for (size_t i = 0; i < n; ++i) {
        const double u = (double)(next(&seed) >> 11) * 0x1p-52 - 1;
        const uint64_t r = next(&seed);
        const double c = 100 + (double)(r % 512);
        const int rare = (r >> 9) % 16 == 0, k = kind == 5 ? rare ? 4 : 0 : kind == 6 ? 0 : kind;
        const double scale[] = {10, 0.99, 0x1p20, 0x1p45, 0x1p70};
        double a = u * c * scale[k], b = c;
        if (kind == 6 && rare) {
            if (r >> 13 & 1) a = __builtin_nan("");
            else b = 0;
        }
        if (wide) {
            ((double *)x)[i] = a;
            ((double *)d)[i] = b;
        } else {
            ((float *)x)[i] = (float)a;
            ((float *)d)[i] = (float)b;
        }
    }
}

// level 0 SSE2, 1 AVX2 with FMA, 2 znver5. arm 0 stock, 1 pass, 2 sleef, 3 gcc.
uint64_t frem_measure(const char *name, int level, int wide, int arm, void *y, const void *x,
                      const void *d, size_t n, size_t rows, size_t reps) {
    Loop *f = 0;
    for (size_t i = 0; i < sizeof loops / sizeof *loops; ++i)
        if (!strcmp(name, loops[i].name)) f = loops[i].arm[level][wide][arm];
    if (!f) return 0;
    const size_t step = n * (wide ? 8 : 4);
    const uint64_t begin = ns();
    for (size_t r = 0; r < reps; ++r)
        for (size_t k = 0; k < rows; ++k)
            f((char *)y + k * step, (const char *)x + k * step, (const char *)d + k * step, n);
    return ns() - begin;
}
