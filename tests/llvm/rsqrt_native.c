/* Zen 5 exhaustive all-2^32 native differential test for the `as-if-rsqrt` LLVM 23 pass!
 * Compiles ordinary C `1.0f / sqrtf(x) <pred> C` through `as-if-rsqrt` (BUILD_KERNELS)
 * and compares against strict unoptimized IEEE-754 `1.0f / sqrtf(x)` across EVERY SINGLE
 * ONE of all 4,294,967,296 binary32 bit patterns (including -0.0, +0.0, subnormals,
 * double-rounding boundaries, ±Inf, and all NaNs)! */
#ifdef BUILD_KERNELS
#include <math.h>
int opt_rsqrt_olt_05(float x)  { return (1.0f / sqrtf(x)) <  0.5f; }
int opt_rsqrt_ole_03(float x)  { return (1.0f / sqrtf(x)) <= 0.3f; }
int opt_rsqrt_ogt_03(float x)  { return (1.0f / sqrtf(x)) >  0.3f; }
int opt_rsqrt_oge_07(float x)  { return (1.0f / sqrtf(x)) >= 0.7f; }
int opt_rsqrt_oeq_03(float x)  { return (1.0f / sqrtf(x)) == 0.3f; }
int opt_rsqrt_one_03(float x)  { return (1.0f / sqrtf(x)) != 0.3f; }
int opt_rsqrt_f64_lt(double x) { return (1.0  / sqrt(x))  <  0.1;  }
#else
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

extern int opt_rsqrt_olt_05(float x);
extern int opt_rsqrt_ole_03(float x);
extern int opt_rsqrt_ogt_03(float x);
extern int opt_rsqrt_oge_07(float x);
extern int opt_rsqrt_oeq_03(float x);
extern int opt_rsqrt_one_03(float x);
extern int opt_rsqrt_f64_lt(double x);

static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

typedef struct {
    uint32_t start, count;
    uint64_t diffs;
    uint32_t first_bad;
} Arg;

static void *sweep(void *p) {
    Arg *A = (Arg *)p;
    uint64_t d = 0;
    uint32_t bad = 0;
    for (uint64_t k = 0; k < A->count; k++) {
        uint32_t u = (uint32_t)(A->start + k);
        volatile float vx = u2f(u);
        float x = vx;
        float r = 1.0f / sqrtf(x);
        if (opt_rsqrt_olt_05(x) != (r <  0.5f) ||
            opt_rsqrt_ole_03(x) != (r <= 0.3f) ||
            opt_rsqrt_ogt_03(x) != (r >  0.3f) ||
            opt_rsqrt_oge_07(x) != (r >= 0.7f) ||
            opt_rsqrt_oeq_03(x) != (r == 0.3f) ||
            opt_rsqrt_one_03(x) != (r != 0.3f)) {
            if (d == 0) bad = u;
            d++;
        }
    }
    A->diffs = d;
    A->first_bad = bad;
    return NULL;
}

int main(void) {
    /* Exhaustive ALL 2^32 binary32 sweep across 6 predicates (25.77B checks!) */
    enum { NT = 16 };
    pthread_t th[NT];
    Arg args[NT];
    uint32_t chunk = (uint32_t)(1u << 28);
    for (int t = 0; t < NT; t++) {
        args[t].start = (uint32_t)t * chunk;
        args[t].count = chunk;
        args[t].diffs = 0;
        args[t].first_bad = 0;
        pthread_create(&th[t], NULL, sweep, &args[t]);
    }
    uint64_t diffs = 0;
    uint32_t bad = 0;
    for (int t = 0; t < NT; t++) {
        pthread_join(th[t], NULL);
        if (args[t].diffs && diffs == 0) bad = args[t].first_bad;
        diffs += args[t].diffs;
    }
    /* Binary64 edge cases including -0.0, +0.0, 99.99999999999999, 100.0, 100.00000000000001, NaN, ±Inf */
    const double dtests[] = {
        -INFINITY, -100.0, -1e-300, -0.0, 0.0, 1e-320, 99.99999999999997,
        99.99999999999999, 100.0, 100.00000000000001, 100.00000000000003,
        1e300, INFINITY, NAN
    };
    uint64_t d64_diffs = 0;
    for (size_t i = 0; i < sizeof(dtests) / sizeof(dtests[0]); i++) {
        volatile double vx = dtests[i];
        double x = vx;
        double r = 1.0 / sqrt(x);
        if (opt_rsqrt_f64_lt(x) != (r < 0.1)) d64_diffs++;
    }
    printf("as-if-rsqrt LLVM 23 native check: f32 all-2^32 x 6 preds = %llu/25769803776 diffs "
           "| f64 edges = %llu/14 diffs\n",
           (unsigned long long)diffs, (unsigned long long)d64_diffs);
    if (diffs || d64_diffs) {
        fprintf(stderr, "FATAL: mismatch at f32=0x%08x!\n", bad);
        return 1;
    }
    return 0;
}
#endif
