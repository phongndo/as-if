/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-lgamma` Pass (`llvm/Lgamma.h`).
 *
 * Compiles 10 C kernels covering unimodal `lgammaf(fabsf(x))` and `lgammaf(x*x)`
 * across every predicate class (OLT, OLE, OGT, OGE, OEQ, ONE, below-min constant fold,
 * pole `+Inf`, negative zero, unordered negation), sweeps ALL 2^32 x 10 =
 * 42,949,672,960 checks against 0-ULP pure-FP32 `as_if_lgammaf_cr`, and benchmarks latency!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float lgammaf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_lg_lt_2(float x)       { return lgammaf(fabsf(x)) <  2.0f; }
__attribute__((noinline)) int k_lg_le_0(float x)       { return lgammaf(fabsf(x)) <= 0.0f; }
__attribute__((noinline)) int k_lg_lt_neg05(float x)   { return lgammaf(fabsf(x)) < -0.5f; }
__attribute__((noinline)) int k_lg_gt_1(float x)       { return lgammaf(fabsf(x)) >  1.0f; }
__attribute__((noinline)) int k_lg_ge_0(float x)       { return lgammaf(fabsf(x)) >= 0.0f; }
__attribute__((noinline)) int k_lg_eq_0(float x)       { return lgammaf(fabsf(x)) == 0.0f; }
__attribute__((noinline)) int k_lg_eq_pinf(float x)    { return lgammaf(fabsf(x)) == __builtin_inff(); }
__attribute__((noinline)) int k_lg_ne_0(float x)       { return lgammaf(fabsf(x)) != 0.0f; }
__attribute__((noinline)) int k_lg_not_ge_half(float x){ return !(lgammaf(fabsf(x)) >= 0.5f); }
__attribute__((noinline)) int k_lg_sq_lt_1(float x)    { return lgammaf(x * x) < 1.0f; }

__attribute__((noinline)) int k_bench_lg_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (lgammaf(fabsf(a[i])) < 2.0f); return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_lg_lt_2(float x);
extern int k_lg_le_0(float x);
extern int k_lg_lt_neg05(float x);
extern int k_lg_gt_1(float x);
extern int k_lg_ge_0(float x);
extern int k_lg_eq_0(float x);
extern int k_lg_eq_pinf(float x);
extern int k_lg_ne_0(float x);
extern int k_lg_not_ge_half(float x);
extern int k_lg_sq_lt_1(float x);
extern int k_bench_lg_asif(const float *a, int n);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

typedef struct { uint64_t start, end, errs; uint32_t first_u; int first_k; } Job;

static void *worker(void *arg) {
    Job *j = (Job *)arg;
    uint64_t errs = 0;
    const float pinf = __builtin_inff();
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x  = asif_mc_u2f((uint32_t)u);
        float lg = as_if_lgammaf_cr(fabsf(x));
        float ls = as_if_lgammaf_cr(x * x);
        int r0 = (lg <  2.0f),   g0 = k_lg_lt_2(x);
        int r1 = (lg <= 0.0f),   g1 = k_lg_le_0(x);
        int r2 = (lg < -0.5f),   g2 = k_lg_lt_neg05(x);
        int r3 = (lg >  1.0f),   g3 = k_lg_gt_1(x);
        int r4 = (lg >= 0.0f),   g4 = k_lg_ge_0(x);
        int r5 = (lg == 0.0f),   g5 = k_lg_eq_0(x);
        int r6 = (lg == pinf),   g6 = k_lg_eq_pinf(x);
        int r7 = (lg != 0.0f),   g7 = k_lg_ne_0(x);
        int r8 = !(lg >= 0.5f),  g8 = k_lg_not_ge_half(x);
        int r9 = (ls <  1.0f),   g9 = k_lg_sq_lt_1(x);
        if (r0 != g0 || r1 != g1 || r2 != g2 || r3 != g3 || r4 != g4 ||
            r5 != g5 || r6 != g6 || r7 != g7 || r8 != g8 || r9 != g9) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0!=g0)?0:(r1!=g1)?1:(r2!=g2)?2:(r3!=g3)?3:(r4!=g4)?4:
                             (r5!=g5)?5:(r6!=g6)?6:(r7!=g7)?7:(r8!=g8)?8:9;
            }
            ++errs;
        }
    }
    j->errs = errs;
    return NULL;
}

__attribute__((noinline)) static int bench_lg_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_lgammaf_cr(fabsf(a[i])) < 2.0f); return c;
}

int main(void) {
    enum { NT = 16 };
    pthread_t th[NT]; Job jobs[NT];
    uint64_t chunk = (1ULL << 32) / NT;
    uint64_t t0 = now_ns();
    for (int t = 0; t < NT; ++t) {
        jobs[t].start = (uint64_t)t * chunk;
        jobs[t].end   = (uint64_t)(t + 1) * chunk;
        jobs[t].errs  = 0;
        pthread_create(&th[t], NULL, worker, &jobs[t]);
    }
    uint64_t total_errs = 0;
    for (int t = 0; t < NT; ++t) {
        pthread_join(th[t], NULL);
        if (jobs[t].errs && total_errs == 0) {
            fprintf(stderr, "FAIL: first diff at u=0x%08x kernel=%d\n",
                    jobs[t].first_u, jobs[t].first_k);
        }
        total_errs += jobs[t].errs;
    }
    double sweep_s = (double)(now_ns() - t0) / 1e9;
    printf("lgamma-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");
    if (total_errs != 0) return 1;

    enum { N = 1048576, TRIALS = 15 };
    float *buf = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0x16a44a01u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -8.0f + (16.0f * (float)(rng >> 8) / 16777216.0f);
    }
    double tl_as[TRIALS], tl_cr[TRIALS];
    int c1 = 0, c2 = 0;
    for (int tr = 0; tr < TRIALS; ++tr) {
        uint64_t a0 = now_ns(); c1 = k_bench_lg_asif(buf, N); uint64_t a1 = now_ns();
        c2 = bench_lg_cr(buf, N);                             uint64_t a2 = now_ns();
        tl_as[tr] = (double)(a1 - a0) / (double)N;
        tl_cr[tr] = (double)(a2 - a1) / (double)N;
    }
    qsort(tl_as, TRIALS, sizeof(double), cmp_double);
    qsort(tl_cr, TRIALS, sizeof(double), cmp_double);
    printf("  lgamma(|x|)<2: as-if=%.4f ns/el | cr=%.4f ns/el (%.2fx speedup, cnt=%d/%d)\n",
           tl_as[TRIALS/2], tl_cr[TRIALS/2], tl_cr[TRIALS/2] / tl_as[TRIALS/2], c1, c2);
    free(buf);
    return (c1 == c2) ? 0 : 1;
}
#endif
