/* Compare the leaf functions of an image with the C code: image_leaf LIBRARY COUNT.
 *
 * as_if_bf16, which only the library for arm64 has, runs on all 2^32 inputs against its definition:
 * the upper half of a binary32 word, rounded to nearest even, and a quiet NaN for a NaN. The other
 * two run on COUNT inputs each, which is a sample. A third of the first arguments are any words, a
 * third are near the points where the rounding to binary32 changes, and a third are other positive
 * numbers. */
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "../../kernels/square_mean.h"
#include "../../kernels/observed_scale.h"

static uint64_t state = 0x9e3779b97f4a7c15;
static uint64_t next(void) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545f4914f6cdd1d;
}

static uint32_t bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static uint64_t packed(int accepted, float x) {
    return accepted ? (uint64_t)1 << 32 | bits(x) : 0;
}

static uint32_t count(void) {
    uint32_t r = (uint32_t)next();
    return r >> 28 == 0 ? r & 3 : r >> (next() % 32);
}

/* A sum of n squares. */
static double sum(uint64_t i, uint32_t n) {
    if (i % 3 == 0) return as_if_sum_value(next());
    uint64_t e = 0x3ff - 30 + next() % 60, r = next();
    double x = as_if_sum_value(e << 52 | r >> 12);
    if (i % 3 == 1) return x;
    /* The mean is a few words away from a midpoint of binary32. */
    x = as_if_sum_value((as_if_sum_word(x) >> 29 << 29) + ((uint64_t)1 << 28));
    return as_if_sum_value(as_if_sum_word(x * (double)n) + next() % 9 - 4);
}

int main(int argc, char **argv) {
    void *library = argc == 3 ? dlopen(argv[1], RTLD_NOW) : NULL;
    if (!library) return fprintf(stderr, "image_leaf LIBRARY COUNT\n"), 2;
    uint64_t (*guard)(double, uint32_t) = dlsym(library, "as_if_mean_guard_leaf");
    uint64_t (*scale)(double, uint32_t, double, float) = dlsym(library, "as_if_try_scale_leaf");
    uint32_t (*bf16)(uint32_t) = dlsym(library, "as_if_bf16");
    if (!guard || !scale) return fprintf(stderr, "a function is missing\n"), 2;

    uint64_t inputs = strtoull(argv[2], NULL, 10), wrong[3] = {0}, accepted[2] = {0};
    static const float EPS[] = {0, 1e-6f, 1e-5f, 1, 0x1p-149f, 0x1p127f};
    for (uint64_t i = 0; i < inputs; i++) {
        uint32_t n = count();
        double t = sum(i, n);
        float x = 0;
        int k = as_if_mean_guard(t, n, &x);
        accepted[0] += k != 0;
        wrong[0] += guard(t, n) != packed(k, x);

        double reciprocal = i % 16 == 5 ? as_if_sum_value(next()) : 1.0 / (double)n;
        float eps = EPS[next() % (sizeof EPS / sizeof *EPS)];
        x = 0;
        k = as_if_try_scale(t, n, reciprocal, eps, &x);
        accepted[1] += k != 0;
        wrong[1] += scale(t, n, reciprocal, eps) != packed(k, x);
    }
    printf("as_if_mean_guard_leaf: %" PRIu64 " inputs, %" PRIu64 " accepted, %" PRIu64 " differ\n",
        inputs, accepted[0], wrong[0]);
    printf("as_if_try_scale_leaf: %" PRIu64 " inputs, %" PRIu64 " accepted, %" PRIu64 " differ\n",
        inputs, accepted[1], wrong[1]);
    if (bf16) {
        for (uint64_t i = 0; i >> 32 == 0; i++) {
            uint32_t u = (uint32_t)i, high = u >> 16, rest = u & 0xffff;
            int nan = (u & 0x7fffffff) > 0x7f800000;
            int up = rest > 0x8000 || (rest == 0x8000 && (high & 1));
            wrong[2] += bf16(u) != (nan ? high | 0x40 : high + (uint32_t)up);
        }
        printf("as_if_bf16: all 2^32 inputs, %" PRIu64 " differ\n", wrong[2]);
    }
    return (wrong[0] | wrong[1] | wrong[2]) != 0;
}
