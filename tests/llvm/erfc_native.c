/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-erfc` Pass (`llvm/Erfc.h`).
 *
 * Sweeps ALL 2^32 binary32 inputs x 10 compiled LLVM 23 kernels = 42,949,672,960
 * checks (including antitone p-value test erfcf(x) < 0.05f, subnormal tail
 * erfcf(x) < 1e-40f, finite upper plateau == 2.0f, finite lower plateau == 0.0f,
 * out-of-range < 0.0f and > 2.0f, unordered NaN handling, and the 150-digit
 * binary64 double-rounding trap threshold 0x3f800085 at x = 0xb76c9f62)
 * against our pure-FP32 0-ULP `as_if_erfcf_cr`.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_erfc_lt_005(float x)   { return erfcf(x) <  0.05f; }
__attribute__((noinline)) int k_erfc_le_1(float x)     { return erfcf(x) <= 1.0f; }
__attribute__((noinline)) int k_erfc_eq_2(float x)     { return erfcf(x) == 2.0f; }
__attribute__((noinline)) int k_erfc_eq_0(float x)     { return erfcf(x) == 0.0f; }
__attribute__((noinline)) int k_erfc_lt_0(float x)     { return erfcf(x) <  0.0f; }
__attribute__((noinline)) int k_erfc_gt_2(float x)     { return erfcf(x) >  2.0f; }
__attribute__((noinline)) int k_erfc_lt_sub(float x)   { return erfcf(x) <  1e-40f; }
__attribute__((noinline)) int k_erfc_not_le_05(float x){ return !(erfcf(x) <= 0.5f); }
__attribute__((noinline)) int k_erfc_le_trap(float x)  { return erfcf(x) <= 1.0000158548355103f; } /* 0x3f800085! */
__attribute__((noinline)) int k_erfc_ne_1(float x)     { return erfcf(x) != 1.0f; }

__attribute__((noinline)) int k_bench_erfc_pval_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 0.05f);
    return c;
}

__attribute__((noinline)) int k_bench_erfc_sub_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 1e-40f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_erfc_lt_005(float x);
extern int k_erfc_le_1(float x);
extern int k_erfc_eq_2(float x);
extern int k_erfc_eq_0(float x);
extern int k_erfc_lt_0(float x);
extern int k_erfc_gt_2(float x);
extern int k_erfc_lt_sub(float x);
extern int k_erfc_not_le_05(float x);
extern int k_erfc_le_trap(float x);
extern int k_erfc_ne_1(float x);
extern int k_bench_erfc_pval_asif(const float *a, int n);
extern int k_bench_erfc_sub_asif(const float *a, int n);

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
    const float trap = asif_mc_u2f(0x3f800085u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float e = as_if_erfcf_cr(x);
        int r0 = (e <  0.05f),  g0 = k_erfc_lt_005(x);
        int r1 = (e <= 1.0f),   g1 = k_erfc_le_1(x);
        int r2 = (e == 2.0f),   g2 = k_erfc_eq_2(x);
        int r3 = (e == 0.0f),   g3 = k_erfc_eq_0(x);
        int r4 = (e <  0.0f),   g4 = k_erfc_lt_0(x);
        int r5 = (e >  2.0f),   g5 = k_erfc_gt_2(x);
        int r6 = (e <  1e-40f), g6 = k_erfc_lt_sub(x);
        int r7 = !(e <= 0.5f),  g7 = k_erfc_not_le_05(x);
        int r8 = (e <= trap),   g8 = k_erfc_le_trap(x);
        int r9 = (e != 1.0f),   g9 = k_erfc_ne_1(x);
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

__attribute__((noinline)) static int bench_erfc_pval_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 0.05f);
    return c;
}

__attribute__((noinline)) static int bench_erfc_sub_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erfcf(a[i]) < 1e-40f);
    return c;
}

int main(void) {
    if (asif_mc_f2u(1.0000158548355103f) != 0x3f800085u) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(1.0000158548355103f));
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
    printf("as-if-erfc exhaustive 2^32 x 10 kernels (42.95B checks): errs=%llu (%.2fs)\n",
           (unsigned long long)total_errs, sweep_s);
    if (total_errs != 0) return 1;

    const int N = 65536;
    const int TRIALS = 15;
    float *buf = (float *)malloc((size_t)N * sizeof(float));
    uint32_t rng = 0x2468ACE1u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf[i] = -3.0f + 13.0f * u;
    }

    int c0_b = bench_erfc_pval_base(buf, N), c0_o = k_bench_erfc_pval_asif(buf, N);
    int c1_b = bench_erfc_sub_base(buf, N),  c1_o = k_bench_erfc_sub_asif(buf, N);
    if (c0_b != c0_o || c1_b != c1_o) {
        fprintf(stderr, "FAIL bench count mismatch!\n");
        free(buf); return 1;
    }

    double tb0[15], to0[15], tb1[15], to1[15];
    volatile int sink = 0;
    for (int t = 0; t < TRIALS; ++t) {
        uint64_t a0 = now_ns(); sink ^= bench_erfc_pval_base(buf, N); uint64_t a1 = now_ns();
        uint64_t b0 = now_ns(); sink ^= k_bench_erfc_pval_asif(buf, N); uint64_t b1 = now_ns();
        uint64_t c0 = now_ns(); sink ^= bench_erfc_sub_base(buf, N); uint64_t c1 = now_ns();
        uint64_t d0 = now_ns(); sink ^= k_bench_erfc_sub_asif(buf, N); uint64_t d1 = now_ns();
        tb0[t] = (double)(a1 - a0) / (double)N;
        to0[t] = (double)(b1 - b0) / (double)N;
        tb1[t] = (double)(c1 - c0) / (double)N;
        to1[t] = (double)(d1 - d0) / (double)N;
    }
    qsort(tb0, TRIALS, sizeof(double), cmp_double);
    qsort(to0, TRIALS, sizeof(double), cmp_double);
    qsort(tb1, TRIALS, sizeof(double), cmp_double);
    qsort(to1, TRIALS, sizeof(double), cmp_double);
    printf("bench erfc(x)<0.05 : base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb0[TRIALS/2], to0[TRIALS/2], tb0[TRIALS/2] / to0[TRIALS/2], c0_o);
    printf("bench erfc(x)<1e-40: base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb1[TRIALS/2], to1[TRIALS/2], tb1[TRIALS/2] / to1[TRIALS/2], c1_o);
    free(buf);
    (void)sink;
    return 0;
}

#endif
