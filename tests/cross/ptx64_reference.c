/* The CPU side of the device test of kernels/ptx/math64: the results of the same headers.
 *
 *   reference digest NAME BLOCKS OUT     the digest of each block of 2^20 pseudorandom inputs
 *   reference list NAME IN OUT           the word of each result, for the columns x, y, z in IN
 *   reference sums NAME IN OUT           the digest of each 1,024 rows of IN with their results
 *   reference random NAME BLOCK OUT      the words of the results of one block
 *   reference inputs NAME BLOCK INDEX    the input INDEX of a block
 *
 * With CORE_MATH it calls the functions `cr_NAME` of CORE-MATH, which is not in this repository. Of
 * the four functions that CORE-MATH does not have, the exact remainders are those of the host's
 * library, and the fused operations are the host's instructions. */
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

#include "../../kernels/ptx/math64/library.c"

#ifdef CORE_MATH
#define UNARY64(name) double cr_##name(double);
#define BINARY64(name) double cr_##name(double, double);
#define BINARY32(name) float cr_##name(float, float);
#define TERNARY64(name) double cr_##name(double, double, double);
#define TERNARY32(name) float cr_##name(float, float, float);
#include "ptx64_functions.inc"
#undef UNARY64
#undef BINARY64
#undef BINARY32
#undef TERNARY64
#undef TERNARY32
double cr_fmod(double x, double y) { return fmod(x, y); }
float cr_fmodf(float x, float y) { return fmodf(x, y); }
double cr_fma(double x, double y, double z) { return __builtin_fma(x, y, z); }
float cr_fmaf(float x, float y, float z) { return __builtin_fmaf(x, y, z); }
#define CALL(name) cr_##name
#else
#define CALL(name) as_if_##name##_cr
#endif
#include "ptx64_calls.h"

static const struct entry {
    const char *name;
    int arguments;
    asif_input (*input)(uint64_t);
    uint64_t (*words)(asif_input);
} table[] = {
#define UNARY64(name) {#name, 1, name##_input, name##_words},
#define BINARY64(name) {#name, 2, name##_input, name##_words},
#define BINARY32(name) {#name, 2, name##_input, name##_words},
#define TERNARY64(name) {#name, 3, name##_input, name##_words},
#define TERNARY32(name) {#name, 3, name##_input, name##_words},
#include "ptx64_functions.inc"
};

enum { Bits = 20 };
static const struct entry *f;
static uint64_t count, *out;
static asif_input *in;
static atomic_uint_fast64_t next;

static void *digests(void *unused) {
    (void)unused;
    for (uint64_t b; (b = atomic_fetch_add(&next, 1)) < count;) {
        uint64_t sum = 0;
        for (uint64_t i = b << Bits; i < (b + 1) << Bits; i++) {
            asif_input a = f->input(i);
            sum += asif_digest(a, f->words(a));
        }
        out[b] = sum;
    }
    return NULL;
}

static void *results(void *unused) {
    (void)unused;
    for (uint64_t b; (b = atomic_fetch_add(&next, 256)) < count;)
        for (uint64_t i = b; i < count && i < b + 256; i++) out[i] = f->words(in[i]);
    return NULL;
}

static void run(void *(*work)(void *)) {
    const char *set = getenv("THREADS");
    int threads = set ? atoi(set) : 8;
    pthread_t pool[256];
    if (threads < 1 || threads > 256) exit(2);
    for (int t = 0; t < threads; t++)
        if (pthread_create(&pool[t], NULL, work, NULL)) exit(2);
    for (int t = 0; t < threads; t++) pthread_join(pool[t], NULL);
}

static void *memory(uint64_t n, size_t size) {
    void *p = calloc(n + 1, size);
    if (!p) exit(2);
    return p;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    for (size_t i = 0; i < sizeof table / sizeof *table; i++)
        if (!strcmp(table[i].name, argv[2])) f = &table[i];
    if (!f) return 2;
    if (!strcmp(argv[1], "inputs")) {
        asif_input a = f->input((strtoull(argv[3], NULL, 0) << Bits) + strtoull(argv[4], NULL, 0));
        printf("%016llx %016llx %016llx: %016llx\n", (unsigned long long)a.x, (unsigned long long)a.y,
               (unsigned long long)a.z, (unsigned long long)f->words(a));
        return 0;
    }
    if (!strcmp(argv[1], "digest")) {
        count = strtoull(argv[3], NULL, 0);
        out = memory(count, 8);
        run(digests);
    } else if (!strcmp(argv[1], "random")) {
        uint64_t first = strtoull(argv[3], NULL, 0) << Bits;
        count = 1 << Bits;
        in = memory(count, sizeof *in), out = memory(count, 8);
        for (uint64_t i = 0; i < count; i++) in[i] = f->input(first + i);
        run(results);
    } else if (!strcmp(argv[1], "list") || !strcmp(argv[1], "sums")) {
        FILE *file = fopen(argv[3], "rb");
        if (!file || fseek(file, 0, SEEK_END)) return 2;
        count = (uint64_t)ftell(file) / 8 / (uint64_t)f->arguments;
        rewind(file);
        in = memory(count, sizeof *in), out = memory(count, 8);
        uint64_t *column = memory(count, 8);
        for (int c = 0; c < f->arguments; c++) {
            if (fread(column, 8, count, file) != count) return 2;
            for (uint64_t i = 0; i < count; i++) (c == 0 ? &in[i].x : c == 1 ? &in[i].y : &in[i].z)[0] = column[i];
        }
        fclose(file);
        run(results);
        if (!strcmp(argv[1], "sums")) {
            for (uint64_t i = 0; i < count; i++) {
                uint64_t w = out[i];
                if (i % 1024 == 0) out[i / 1024] = 0;
                out[i / 1024] += asif_digest(in[i], w);
            }
            count = (count + 1023) / 1024;
        }
    } else return 2;
    FILE *file = fopen(argv[4], "wb");
    if (!file || fwrite(out, 8, count, file) != count || fclose(file)) return 2;
    return 0;
}
