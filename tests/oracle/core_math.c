// Compare the scalar core with CORE-MATH on every binary32 input.
// core_math.py generates core_math_names.inc and compiles both libraries separately.
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FUNCTION(name) extern float cr_##name(float), candidate_##name(float);
#include "core_math_names.inc"
#undef FUNCTION

typedef float (*unary)(float);
static const struct { const char *name; unary reference, candidate; } table[] = {
#define FUNCTION(name) {#name, cr_##name, candidate_##name},
#include "core_math_names.inc"
};

enum { CHUNK = 1 << 20, CHUNKS = 4096 };
static unary reference, candidate;
static uint32_t planted;  // Input whose candidate result is corrupted, or 0.
static atomic_uint next;
static atomic_ullong inputs, mismatches, signaling;

static uint32_t bits(float x) { uint32_t w; memcpy(&w, &x, 4); return w; }
static int nan_bits(uint32_t w) { return (w & 0x7fffffff) > 0x7f800000; }

static void *work(void *unused) {
    (void)unused;
    for (unsigned chunk; (chunk = next++) < CHUNKS;) {
        uint64_t bad = 0, quiet = 0;
        for (uint32_t i = 0; i < CHUNK; ++i) {
            uint32_t w = chunk * CHUNK + i;
            float x;
            memcpy(&x, &w, 4);
            uint32_t r = bits(reference(x)), c = bits(candidate(x));
            if (planted && w == planted) c ^= 1;
            if (nan_bits(r) && nan_bits(c)) quiet += !(c & 0x400000);
            else if (r != c && !bad++)
                fprintf(stderr, "x=%08x reference=%08x candidate=%08x\n", w, r, c);
        }
        inputs += CHUNK;
        mismatches += bad;
        signaling += quiet;
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    int threads = atoi(argv[1]);
    planted = (uint32_t)strtoul(argv[2], NULL, 16);
    if (threads < 1 || threads > 256) return 2;
    int failed = 0;
    for (size_t i = 0; i < sizeof table / sizeof *table; ++i) {
        if (strcmp(argv[3], "all") && strcmp(argv[3], table[i].name)) continue;
        reference = table[i].reference;
        candidate = table[i].candidate;
        next = 0;
        inputs = mismatches = signaling = 0;
        pthread_t pool[256];
        for (int t = 0; t < threads; ++t)
            if (pthread_create(&pool[t], NULL, work, NULL)) return 2;
        for (int t = 0; t < threads; ++t)
            if (pthread_join(pool[t], NULL)) return 2;
        printf("%s inputs=%llu mismatches=%llu signaling=%llu\n", table[i].name,
               (unsigned long long)inputs, (unsigned long long)mismatches,
               (unsigned long long)signaling);
        fflush(stdout);
        failed |= inputs != 1ull << 32 || mismatches || signaling;
    }
    return failed;
}
