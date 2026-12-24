/* Compare the Q4 tile of an image with scalar C code: image_tile LIBRARY COUNT.
 *
 * Each function runs on COUNT panels of 16 rows with 0 to 12 blocks, which is a sample. The scalar
 * code for the separate product and sum is as_if_q4_q8_dot_scalar of kernels/x86_64/llm_quantdot.h.
 * For the fused one it is the same with fmaf in the last step. Every word of the output has to be
 * equal, and a NaN only has to be a NaN. The words between the outputs of two tokens have to stay as
 * they are.
 *
 * In every second panel all scales pass the checks of kernels/x86_64/q4_columns.h. The fused and the
 * separate functions then have to give the same words. In the others the scales are any words. */
#include <dlfcn.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/q4_columns.h"

enum { ROWS = 16, BLOCKS = 12, TOKENS = 8, STRIDE = 40 };
typedef void tile(const AsIfQ4ColumnBlock *restrict, const AsIfQ8Block *restrict, float *restrict,
    size_t, size_t);

static const struct {
    const char *name;
    size_t tokens;
    int fused;
} NAMES[] = {
    {"as_if_q4_tile1_fused", 1, 1},
    {"as_if_q4_tile1_separate", 1, 0},
    {"as_if_q4_tile8_fused", 8, 1},
    {"as_if_q4_tile8_separate", 8, 0},
};

static uint64_t state = 0x9e3779b97f4a7c15;
static uint64_t next(void) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545f4914f6cdd1d;
}

static float value(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static int same(float x, float y) {
    return (x != x && y != y) || asif_q4_columns_bits(x) == asif_q4_columns_bits(y);
}

static float fused(const AsIfQ4Block *w, const AsIfQ8Block *x, size_t n) {
    float sum = 0;
    for (size_t b = 0; b < n; b++) {
        int32_t dot = 0;
        for (int j = 0; j < 16; j++)
            dot += ((w[b].qs[j] & 15) - 8) * x[b].qs[j] + ((w[b].qs[j] >> 4) - 8) * x[b].qs[j + 16];
        float s = w[b].scale * x[b].scale;
        sum = fmaf(s, (float)dot, sum);
    }
    return sum;
}

int main(int argc, char **argv) {
    void *library = argc == 3 ? dlopen(argv[1], RTLD_NOW) : NULL;
    if (!library) return fprintf(stderr, "image_tile LIBRARY COUNT\n"), 2;
    uint64_t inputs = strtoull(argv[2], NULL, 10);
    static AsIfQ4Block w[ROWS * BLOCKS];
    static AsIfQ8Block x[TOKENS * BLOCKS];
    int bad = 0;
    for (size_t f = 0; f < sizeof NAMES / sizeof *NAMES; f++) {
        tile *function = dlsym(library, NAMES[f].name);
        tile *other = dlsym(library, NAMES[f ^ 1].name);
        if (!function || !other) return fprintf(stderr, "a function is missing\n"), 2;
        uint64_t wrong = 0, unequal = 0, nan = 0;
        for (uint64_t i = 0; i < inputs; i++) {
            size_t n = next() % (BLOCKS + 1), m = ROWS + next() % (STRIDE - ROWS + 1);
            int safe = i % 2 == 0;
            for (size_t k = 0; k < ROWS * n; k++) {
                for (int j = 0; j < 16; j++) w[k].qs[j] = (uint8_t)next();
                uint32_t u = (uint32_t)next();
                /* Any words, or a number of 8 bits near 2^-6. */
                w[k].scale = value(safe ? (u & 0x807f0000) | (112 + u % 16) << 23 : u);
            }
            for (size_t k = 0; k < NAMES[f].tokens * n; k++) {
                x[k].sum_q = 0;
                int whole = next() % 8 == 0;
                for (int j = 0; j < 32; j++) {
                    x[k].qs[j] = whole ? -128 : (int8_t)next();
                    x[k].sum_q += x[k].qs[j];
                }
                uint32_t u = (uint32_t)next();
                x[k].scale = value(safe ? (100 + u % 40) << 23 : u);
            }
            AsIfQ4Columns columns = {0};
            if (n && (asif_q4_columns_pack(w, ROWS, n, &columns) || (safe && !columns.fma_safe)))
                return fprintf(stderr, "the panel is wrong\n"), 2;
            float y[TOKENS * STRIDE], z[TOKENS * STRIDE];
            for (size_t k = 0; k < TOKENS * STRIDE; k++) y[k] = z[k] = 12345.f + (float)k;
            function(columns.panels, x, y, n, m);
            other(columns.panels, x, z, n, m);
            int differ = 0, apart = 0;
            for (size_t k = 0; k < TOKENS * STRIDE; k++) {
                size_t t = k / m, r = k % m;
                float wanted = 12345.f + (float)k;
                if (t < NAMES[f].tokens && r < ROWS)
                    wanted = (NAMES[f].fused ? fused : as_if_q4_q8_dot_scalar)(w + r * n, x + t * n, n);
                nan += wanted != wanted;
                differ |= !same(y[k], wanted);
                apart |= !same(y[k], z[k]);
            }
            wrong += differ != 0;
            unequal += safe && apart;
            asif_q4_columns_free(&columns);
        }
        printf("%s: %" PRIu64 " panels, %" PRIu64 " NaN, %" PRIu64 " differ\n", NAMES[f].name, inputs,
            nan, wrong);
        bad |= wrong != 0;
        /* The other function may be the one with the planted defect. */
        if (unequal) printf("%s: %" PRIu64 " safe panels are not equal\n", NAMES[f].name, unequal);
        bad |= unequal != 0;
    }
    return bad;
}
