/* Call one binary32 function of the image on all 2^32 inputs: image32 LIBRARY THREADS NAME. Print
 * the digest of tests/oracle/neon_sweep.c, which image64_test.py compares with the archived one of
 * the build that the interval oracle checked. For sincosf, count the results that differ from those
 * of sinf and cosf in the image. */
#include "../sweep_threads.h"
#include <dlfcn.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdatomic.h>
#include <string.h>

typedef float unary(float);
typedef void pair(float, float *, float *);

static unary *run, *sine, *cosine;
static pair *both;
static _Atomic uint32_t next;
static _Atomic uint64_t inputs, wrong, digest;

/* The splitmix64 finalizer, a bijection on 64-bit words. */
static uint64_t mix(uint64_t z) {
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
    z = (z ^ z >> 27) * 0x94d049bb133111ebu;
    return z ^ z >> 31;
}

/* Rounding to nearest, and subnormal inputs and results as they are. */
static int nearest_gradual(void) {
#ifdef __aarch64__
    return !(__builtin_arm_rsr64("fpcr") & (3u << 22 | 1u << 24 | 1u << 19 | 3u));
#else
    return fegetround() == FE_TONEAREST && !(__builtin_ia32_stmxcsr() & 0xe040);
#endif
}

static uint32_t bits(float x) {
    uint32_t w;
    memcpy(&w, &x, 4);
    return w;
}

static void *work(void *unused) {
    (void)unused;
    if (!nearest_gradual()) return &next; /* sweep_join rejects this. */
    for (uint32_t chunk; (chunk = next++) < 1u << 16;) {
        uint64_t sum = 0, bad = 0;
        for (uint32_t i = 0; i < 1u << 16; i++) {
            uint32_t w = chunk << 16 | i;
            float x, s, c;
            memcpy(&x, &w, 4);
            if (both) {
                both(x, &s, &c);
                bad += bits(s) != bits(sine(x)) || bits(c) != bits(cosine(x));
                continue;
            }
            uint32_t r = bits(run(x));
            /* All quiet NaNs count as one. A signaling NaN changes the sum. */
            if ((r & 0x7fffffff) >= 0x7fc00000) r = 0x7fc00000;
            sum += mix((uint64_t)w << 32 | r);
        }
        inputs += 1u << 16;
        wrong += bad;
        digest += sum;
    }
    return NULL;
}

int main(int argc, char **argv) {
    static SweepThread pool[256];
    int threads = argc == 4 ? atoi(argv[2]) : 0;
    if (threads < 1 || threads > 256) return 2;
    void *library = dlopen(argv[1], RTLD_NOW);
    if (!library) return fprintf(stderr, "%s\n", dlerror()), 2;
    char name[64];
    snprintf(name, sizeof name, "as_if_%s_cr", argv[3]);
    void *symbol = dlsym(library, name);
    if (!strcmp(argv[3], "sincosf")) {
        both = (pair *)symbol;
        sine = (unary *)dlsym(library, "as_if_sinf_cr");
        cosine = (unary *)dlsym(library, "as_if_cosf_cr");
        if (!sine || !cosine) return 2;
    }
    run = (unary *)symbol;
    if (!symbol) return 2;
    for (int t = 0; t < threads; t++) sweep_start(&pool[t], work, NULL);
    for (int t = 0; t < threads; t++) sweep_join(&pool[t]);
    printf("%s inputs=%" PRIu64 " wrong=%" PRIu64 " digest=%016" PRIx64 "\n", argv[3], inputs,
           wrong, digest);
    return inputs != 1ull << 32 || wrong;
}
