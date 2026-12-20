/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-exp10m1-log10p1` Pass (`llvm/Exp10m1Log10p1.h`).
 *
 * Compiles 10 C kernels (including BOTH genuine IEEE-754 binary64 double-rounding
 * trap thresholds: `0x59c64405` at `x = 0x417d7f60` for `exp10m1f` AND
 * `0xafb64ccf` at `x = 0xb051e173` for `log10p1f`!) through `as-if-exp10m1-log10p1`,
 * sweeps ALL 2^32 x 10 = 42,949,672,960 checks against 0-ULP `as_if_exp10m1f_cr`
 * and `as_if_log10p1f_cr`, and benchmarks latency vs stock glibc `exp10m1f`/`log10p1f`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float exp10m1f(float) __attribute__((const));
extern float log10p1f(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_exp10m1_lt_9(float x)     { return exp10m1f(x) <  9.0f; }
__attribute__((noinline)) int k_exp10m1_eq_m1(float x)    { return exp10m1f(x) == -1.0f; }
__attribute__((noinline)) int k_exp10m1_lt_m1(float x)    { return exp10m1f(x) <  -1.0f; }
__attribute__((noinline)) int k_exp10m1_le_trap(float x)  { return exp10m1f(x) <= 0x1.8c880ap+52f; } /* 0x59c64405! */
__attribute__((noinline)) int k_exp10m1_eq_inf(float x)   { return exp10m1f(x) == INFINITY; }
__attribute__((noinline)) int k_log10p1_lt_1(float x)     { return log10p1f(x) <  1.0f; }
__attribute__((noinline)) int k_log10p1_eq_ninf(float x)  { return log10p1f(x) == -INFINITY; }
__attribute__((noinline)) int k_log10p1_eq_pinf(float x)  { return log10p1f(x) == INFINITY; }
__attribute__((noinline)) int k_log10p1_ge_trap(float x)  { return log10p1f(x) >= -0x1.6c999ep-32f; } /* 0xafb64ccf! */
__attribute__((noinline)) int k_log10p1_not_le_1(float x) { return !(log10p1f(x) <= 1.0f); }

__attribute__((noinline)) int k_bench_exp10m1_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (exp10m1f(a[i]) < 9.0f);
    return c;
}

__attribute__((noinline)) int k_bench_log10p1_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log10p1f(a[i]) < 1.0f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_exp10m1_lt_9(float x);
extern int k_exp10m1_eq_m1(float x);
extern int k_exp10m1_lt_m1(float x);
extern int k_exp10m1_le_trap(float x);
extern int k_exp10m1_eq_inf(float x);
extern int k_log10p1_lt_1(float x);
extern int k_log10p1_eq_ninf(float x);
extern int k_log10p1_eq_pinf(float x);
extern int k_log10p1_ge_trap(float x);
extern int k_log10p1_not_le_1(float x);
extern int k_bench_exp10m1_asif(const float *a, int n);
extern int k_bench_log10p1_asif(const float *a, int n);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

typedef struct {
    uint64_t start, end, errs;
    uint32_t first_u;
    int first_k;
} Job;

static void *worker(void *arg) {
    Job *j = (Job *)arg;
    uint64_t errs = 0;
    const float etrap = asif_mc_u2f(0x59c64405u);
    const float ltrap = asif_mc_u2f(0xafb64ccfu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float e = as_if_exp10m1f_cr(x);
        float l = as_if_log10p1f_cr(x);
        int r0 = (e <  9.0f),      g0 = k_exp10m1_lt_9(x);
        int r1 = (e == -1.0f),     g1 = k_exp10m1_eq_m1(x);
        int r2 = (e <  -1.0f),     g2 = k_exp10m1_lt_m1(x);
        int r3 = (e <= etrap),     g3 = k_exp10m1_le_trap(x);
        int r4 = (e == INFINITY),  g4 = k_exp10m1_eq_inf(x);
        int r5 = (l <  1.0f),      g5 = k_log10p1_lt_1(x);
        int r6 = (l == -INFINITY), g6 = k_log10p1_eq_ninf(x);
        int r7 = (l == INFINITY),  g7 = k_log10p1_eq_pinf(x);
        int r8 = (l >= ltrap),     g8 = k_log10p1_ge_trap(x);
        int r9 = !(l <= 1.0f),     g9 = k_log10p1_not_le_1(x);
        if (r0 != g0 || r1 != g1 || r2 != g2 || r3 != g3 || r4 != g4 ||
            r5 != g5 || r6 != g6 || r7 != g7 || r8 != g8 || r9 != g9) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0 != g0) ? 0 : (r1 != g1) ? 1 : (r2 != g2) ? 2 :
                             (r3 != g3) ? 3 : (r4 != g4) ? 4 : (r5 != g5) ? 5 :
                             (r6 != g6) ? 6 : (r7 != g7) ? 7 : (r8 != g8) ? 8 : 9;
            }
            ++errs;
        }
    }
    j->errs = errs;
    return NULL;
}

__attribute__((noinline)) static int bench_exp10m1_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (exp10m1f(a[i]) < 9.0f);
    return c;
}

__attribute__((noinline)) static int bench_log10p1_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log10p1f(a[i]) < 1.0f);
    return c;
}

int main(void) {
    enum { NT = 16 };
    pthread_t th[NT];
    Job jobs[NT];
    uint64_t chunk = (1ULL << 32) / NT;
    uint64_t t0 = now_ns();
    for (int i = 0; i < NT; ++i) {
        jobs[i].start = (uint64_t)i * chunk;
        jobs[i].end   = (uint64_t)(i + 1) * chunk;
        jobs[i].errs  = 0;
        pthread_create(&th[i], NULL, worker, &jobs[i]);
    }
    uint64_t total_errs = 0;
    uint32_t first_u = 0;
    int first_k = -1;
    for (int i = 0; i < NT; ++i) {
        pthread_join(th[i], NULL);
        if (jobs[i].errs && total_errs == 0) {
            first_u = jobs[i].first_u;
            first_k = jobs[i].first_k;
        }
        total_errs += jobs[i].errs;
    }
    double sec = (double)(now_ns() - t0) * 1e-9;
    printf("exp10m1log10p1-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s)",
           (unsigned long long)total_errs, sec);
    if (total_errs) {
        printf(" FIRST_BAD k=%d u=0x%08x FAIL\n", first_k, first_u);
        return 1;
    }
    printf(" PASS\n");

    enum { N = 1 << 20, REPS = 15 };
    float *ae = (float *)malloc(N * sizeof(float));
    float *al = (float *)malloc(N * sizeof(float));
    uint32_t rng = 0x5c3e91b7u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        ae[i] = -10.0f + 20.0f * u;
        al[i] = -0.99f + 20.0f * u;
    }
    int ce0 = k_bench_exp10m1_asif(ae, N), ce1 = bench_exp10m1_base(ae, N);
    int cl0 = k_bench_log10p1_asif(al, N), cl1 = bench_log10p1_base(al, N);
    if (ce0 != ce1 || cl0 != cl1) {
        fprintf(stderr, "BENCH COUNT MISMATCH: exp10m1 %d vs %d | log10p1 %d vs %d\n", ce0, ce1, cl0, cl1);
        return 1;
    }

    double te_a[REPS], te_b[REPS], tl_a[REPS], tl_b[REPS];
    for (int r = 0; r < REPS; ++r) {
        uint64_t s0 = now_ns(); (void)k_bench_exp10m1_asif(ae, N); uint64_t s1 = now_ns();
        (void)bench_exp10m1_base(ae, N); uint64_t s2 = now_ns();
        (void)k_bench_log10p1_asif(al, N); uint64_t s3 = now_ns();
        (void)bench_log10p1_base(al, N); uint64_t s4 = now_ns();
        te_a[r] = (double)(s1 - s0) / N;
        te_b[r] = (double)(s2 - s1) / N;
        tl_a[r] = (double)(s3 - s2) / N;
        tl_b[r] = (double)(s4 - s3) / N;
    }
    qsort(te_a, REPS, sizeof(double), cmp_double);
    qsort(te_b, REPS, sizeof(double), cmp_double);
    qsort(tl_a, REPS, sizeof(double), cmp_double);
    qsort(tl_b, REPS, sizeof(double), cmp_double);
    printf("  bench exp10m1f(x)<9.0f:  as-if=%.4f ns/el vs glibc=%.4f ns/el (%.2fx speedup, count=%d)\n",
           te_a[REPS / 2], te_b[REPS / 2], te_b[REPS / 2] / te_a[REPS / 2], ce0);
    printf("  bench log10p1f(x)<1.0f:  as-if=%.4f ns/el vs glibc=%.4f ns/el (%.2fx speedup, count=%d)\n",
           tl_a[REPS / 2], tl_b[REPS / 2], tl_b[REPS / 2] / tl_a[REPS / 2], cl0);
    free(ae); free(al);
    return 0;
}
#endif
