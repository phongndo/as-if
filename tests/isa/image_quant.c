/* Compare the checks of quantized weights in an image with their definitions: image_quant LIBRARY
 * COUNT.
 *
 * Each function runs on all 2^32 words of a scale or a number. The two checks do that with one block.
 * They also run on COUNT rows of 0 to 20 blocks, which is a sample.
 *
 * - as_if_nearest_int has to be rintf for numbers up to 4194303 of either sign. For all others it has
 *   to be what the C code of llama.cpp gives.
 * - as_if_q4_weights_ok has to be 1 if each scale has 16 zero bits at the end and is below 2.
 * - as_if_q4_scales_ok has to be 1 if each scale is a zero or a power of two up to 2^112.
 *
 * With AVX-512 VNNI the two checks also have to agree with asif_q4_columns_pack and
 * asif_q4_columns_scales_ok of kernels/x86_64/q4_columns.h, from which they are copied. */
#include <dlfcn.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../kernels/x86_64/q4_columns.h"

enum { BLOCKS = 20, ROWS = 16 };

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

static uint32_t bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static int nearest(float x) {
    if (fabsf(x) <= 4194303.f) return (int)rintf(x);
    return (int)(bits(x + 12582912.f) & 0x007fffff) - 0x00400000;
}

static int weight(float x) { return !(bits(x) & 0xffff) && fabsf(x) < 2; }

static int scale(float x) {
    int e;
    return x == 0 || (frexpf(x, &e) == 0.5f && e <= 113);
}

/* Every byte of the blocks is random. Most of the scales pass the check. */
static float some_weight(void) {
    uint32_t u = (uint32_t)next();
    return value(next() % 32 ? (u & 0xbfff0000) : u);
}

static float some_scale(void) {
    uint32_t u = (uint32_t)next();
    if (next() % 32 == 0) return value(u);
    if (u % 8 == 0) return value(u & 0x80000000);
    if (u % 8 == 1) return value((uint32_t)1 << (u >> 8) % 23);
    return value((1 + (u >> 8) % 239) << 23);
}

int main(int argc, char **argv) {
    void *library = argc == 3 ? dlopen(argv[1], RTLD_NOW) : NULL;
    if (!library) return fprintf(stderr, "image_quant LIBRARY COUNT\n"), 2;
    int (*weights_ok)(const AsIfQ4Block *, size_t) = dlsym(library, "as_if_q4_weights_ok");
    int (*scales_ok)(const AsIfQ8Block *, size_t) = dlsym(library, "as_if_q4_scales_ok");
    int (*nearest_int)(float) = dlsym(library, "as_if_nearest_int");
    if (!weights_ok || !scales_ok || !nearest_int)
        return fprintf(stderr, "a function is missing\n"), 2;

    uint64_t wrong[3] = {0}, right[2] = {0}, inputs = strtoull(argv[2], NULL, 10);
    static AsIfQ4Block w[ROWS * BLOCKS];
    static AsIfQ8Block x[BLOCKS];
    for (uint64_t i = 0; i >> 32 == 0; i++) {
        w[0].scale = x[0].scale = value((uint32_t)i);
        wrong[0] += weights_ok(w, 1) != weight(w[0].scale);
        wrong[1] += scales_ok(x, 1) != scale(x[0].scale);
        wrong[2] += nearest_int(value((uint32_t)i)) != nearest(value((uint32_t)i));
    }
    printf("as_if_nearest_int: all 2^32 inputs, %" PRIu64 " differ\n", wrong[2]);
    printf("as_if_q4_weights_ok: one block, all 2^32 scales, %" PRIu64 " differ\n", wrong[0]);
    printf("as_if_q4_scales_ok: one block, all 2^32 scales, %" PRIu64 " differ\n", wrong[1]);
    int bad = (wrong[0] | wrong[1] | wrong[2]) != 0;

    wrong[0] = wrong[1] = 0;
    for (uint64_t i = 0; i < inputs; i++) {
        size_t n = next() % (BLOCKS + 1);
        int all = 1, ok = 1;
        for (size_t r = 0; r < ROWS; r++) {
            int row = 1;
            for (size_t b = 0; b < n; b++) {
                AsIfQ4Block *block = w + r * n + b;
                for (int j = 0; j < 16; j++) block->qs[j] = (uint8_t)next();
                block->scale = some_weight();
                row &= weight(block->scale);
            }
            all &= row;
            right[0] += row != 0;
            wrong[0] += weights_ok(w + r * n, n) != row;
        }
        for (size_t b = 0; b < n; b++) {
            x[b].sum_q = (int32_t)next();
            for (int j = 0; j < 32; j++) x[b].qs[j] = (int8_t)next();
            x[b].scale = some_scale();
            ok &= scale(x[b].scale);
        }
        right[1] += ok != 0;
        wrong[1] += scales_ok(x, n) != ok;
#if defined(__x86_64__) && defined(__AVX512VNNI__)
        AsIfQ4Columns columns;
        wrong[1] += asif_q4_columns_scales_ok(x, n) != ok;
        if (n) {
            if (asif_q4_columns_pack(w, ROWS, n, &columns)) return 2;
            wrong[0] += columns.fma_safe != all;
            asif_q4_columns_free(&columns);
        }
#else
        (void)all;
#endif
    }
    printf("as_if_q4_weights_ok: %" PRIu64 " rows, %" PRIu64 " pass, %" PRIu64 " differ\n",
        inputs * ROWS, right[0], wrong[0]);
    printf("as_if_q4_scales_ok: %" PRIu64 " rows, %" PRIu64 " pass, %" PRIu64 " differ\n", inputs,
        right[1], wrong[1]);
    return bad || (wrong[0] | wrong[1]) != 0;
}
