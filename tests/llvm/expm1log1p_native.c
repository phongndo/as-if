/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-expm1-log1p` Pass (`llvm/Expm1Log1p.h`).
 *
 * Compiles 10 real C functions (covering `expm1f` total monotone, finite lower
 * saturation plateau `expm1f(x) == -1.0f`, impossible `expm1f(x) < -1.0f`,
 * `log1pf` `ShiftedPoleMonotone` poles `== -Inf` / `== +Inf`, the 130-digit
 * `binary64` double-rounding trap threshold `0x3ecdeee1` at `x = 0x3efd81ad`,
 * ordered & unordered predicates, and out-of-domain `x < -1` NaN propagation)
 * through `opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-expm1-log1p),default<O3>"`,
 * sweeps ALL 2^32 binary32 inputs x 10 kernels = 42,949,672,960 checks (16 threads
 * on AMD Zen 5) against our 0-ULP pure-FP32 `as_if_expm1f_cr` / `as_if_log1pf_cr`
 * oracles, and benchmarks paired-block latency against stock glibc `expm1f`/`log1pf`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_expm1_lt_2(float x)     { return expm1f(x) <  2.0f; }
__attribute__((noinline)) int k_expm1_eq_m1(float x)    { return expm1f(x) == -1.0f; }
__attribute__((noinline)) int k_expm1_lt_m1(float x)    { return expm1f(x) <  -1.0f; }
__attribute__((noinline)) int k_expm1_eq_inf(float x)   { return expm1f(x) == INFINITY; }
__attribute__((noinline)) int k_expm1_ne_0(float x)     { return expm1f(x) != 0.0f; }
__attribute__((noinline)) int k_log1p_lt_2(float x)     { return log1pf(x) <  2.0f; }
__attribute__((noinline)) int k_log1p_eq_ninf(float x)  { return log1pf(x) == -INFINITY; }
__attribute__((noinline)) int k_log1p_eq_pinf(float x)  { return log1pf(x) == INFINITY; }
__attribute__((noinline)) int k_log1p_le_trap(float x)  { return log1pf(x) <= 0.40221312642097473f; } /* 0x3ecdeee1! */
__attribute__((noinline)) int k_log1p_not_le_1(float x) { return !(log1pf(x) <= 1.0f); }

__attribute__((noinline)) int k_bench_expm1_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (expm1f(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) int k_bench_log1p_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log1pf(a[i]) < 2.0f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_expm1_lt_2(float x);
extern int k_expm1_eq_m1(float x);
extern int k_expm1_lt_m1(float x);
extern int k_expm1_eq_inf(float x);
extern int k_expm1_ne_0(float x);
extern int k_log1p_lt_2(float x);
extern int k_log1p_eq_ninf(float x);
extern int k_log1p_eq_pinf(float x);
extern int k_log1p_le_trap(float x);
extern int k_log1p_not_le_1(float x);
extern int k_bench_expm1_asif(const float *a, int n);
extern int k_bench_log1p_asif(const float *a, int n);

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
    const float trap = asif_mc_u2f(0x3ecdeee1u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float e = as_if_expm1f_cr(x);
        float l = as_if_log1pf_cr(x);
        int r0 = (e <  2.0f),      g0 = k_expm1_lt_2(x);
        int r1 = (e == -1.0f),     g1 = k_expm1_eq_m1(x);
        int r2 = (e <  -1.0f),     g2 = k_expm1_lt_m1(x);
        int r3 = (e == INFINITY),  g3 = k_expm1_eq_inf(x);
        int r4 = (e != 0.0f),      g4 = k_expm1_ne_0(x);
        int r5 = (l <  2.0f),      g5 = k_log1p_lt_2(x);
        int r6 = (l == -INFINITY), g6 = k_log1p_eq_ninf(x);
        int r7 = (l == INFINITY),  g7 = k_log1p_eq_pinf(x);
        int r8 = (l <= trap),      g8 = k_log1p_le_trap(x);
        int r9 = !(l <= 1.0f),     g9 = k_log1p_not_le_1(x);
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

__attribute__((noinline)) static int bench_expm1_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (expm1f(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) static int bench_log1p_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (log1pf(a[i]) < 2.0f);
    return c;
}

int main(void) {
    if (asif_mc_f2u(0.40221312642097473f) != 0x3ecdeee1u) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(0.40221312642097473f));
        return 1;
    }

    const int NT = 16;
    pthread_t th[16];
    Job jobs[16];
    uint64_t t0 = now_ns();
    uint64_t chunk = (1ULL << 32) / (uint64_t)NT;
    for (int i = 0; i < NT; ++i) {
        jobs[i].start = (uint64_t)i * chunk;
        jobs[i].end = (i == NT - 1) ? (1ULL << 32) : jobs[i].start + chunk;
        jobs[i].errs = 0; jobs[i].first_u = 0; jobs[i].first_k = -1;
        pthread_create(&th[i], NULL, worker, &jobs[i]);
    }
    uint64_t total_errs = 0;
    for (int i = 0; i < NT; ++i) {
        pthread_join(th[i], NULL);
        if (jobs[i].errs) {
            fprintf(stderr, "FAIL thread %d: %llu errs, first u=0x%08x k=%d\n",
                    i, (unsigned long long)jobs[i].errs, jobs[i].first_u, jobs[i].first_k);
        }
        total_errs += jobs[i].errs;
    }
    double sweep_s = (double)(now_ns() - t0) * 1e-9;
    printf("as-if-expm1-log1p exhaustive 2^32 x 10 kernels (42.95B checks): errs=%llu (%.2fs)\n",
           (unsigned long long)total_errs, sweep_s);
    if (total_errs != 0) return 1;

    const int N = 65536;
    const int TRIALS = 15;
    float *buf_e = (float *)malloc((size_t)N * sizeof(float));
    float *buf_l = (float *)malloc((size_t)N * sizeof(float));
    uint32_t rng = 0x2468ACE1u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf_e[i] = -10.0f + 20.0f * u;
        buf_l[i] = -0.95f + 20.0f * u;
    }

    int ce_b = bench_expm1_base(buf_e, N), ce_o = k_bench_expm1_asif(buf_e, N);
    int cl_b = bench_log1p_base(buf_l, N), cl_o = k_bench_log1p_asif(buf_l, N);
    if (ce_b != ce_o || cl_b != cl_o) {
        fprintf(stderr, "FAIL bench count mismatch: expm1 %d vs %d, log1p %d vs %d\n",
                ce_b, ce_o, cl_b, cl_o);
        free(buf_e); free(buf_l); return 1;
    }

    double tb_e[15], to_e[15], tb_l[15], to_l[15];
    volatile int sink = 0;
    for (int t = 0; t < TRIALS; ++t) {
        uint64_t a0 = now_ns(); sink ^= bench_expm1_base(buf_e, N); uint64_t a1 = now_ns();
        uint64_t b0 = now_ns(); sink ^= k_bench_expm1_asif(buf_e, N); uint64_t b1 = now_ns();
        uint64_t c0 = now_ns(); sink ^= bench_log1p_base(buf_l, N); uint64_t c1 = now_ns();
        uint64_t d0 = now_ns(); sink ^= k_bench_log1p_asif(buf_l, N); uint64_t d1 = now_ns();
        tb_e[t] = (double)(a1 - a0) / (double)N;
        to_e[t] = (double)(b1 - b0) / (double)N;
        tb_l[t] = (double)(c1 - c0) / (double)N;
        to_l[t] = (double)(d1 - d0) / (double)N;
    }
    qsort(tb_e, TRIALS, sizeof(double), cmp_double);
    qsort(to_e, TRIALS, sizeof(double), cmp_double);
    qsort(tb_l, TRIALS, sizeof(double), cmp_double);
    qsort(to_l, TRIALS, sizeof(double), cmp_double);
    printf("bench expm1(x)<2.0: base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_e[TRIALS/2], to_e[TRIALS/2], tb_e[TRIALS/2] / to_e[TRIALS/2], ce_o);
    printf("bench log1p(x)<2.0: base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_l[TRIALS/2], to_l[TRIALS/2], tb_l[TRIALS/2] / to_l[TRIALS/2], cl_o);
    free(buf_e); free(buf_l);
    (void)sink;
    return 0;
}

#endif
