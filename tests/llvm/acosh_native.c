/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-acosh` Pass (`llvm/Acosh.h`).
 *
 * Sweeps ALL 2^32 binary32 inputs x 10 compiled LLVM 23 kernels = 42,949,672,960
 * checks (including exact zero/inf preimages, non-negativity, unordered NaN
 * domain handling, BOTH 150-digit binary64 trap thresholds 0x4254d1f9/0x42845a89,
 * and the 3rd NVIDIA CUDA FP64 TMD bug threshold 0x422e4a21 at x = 0x5e68984e)
 * against our pure-FP32 0-ULP `as_if_acoshf_cr`.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_acosh_lt_2(float x)      { return acoshf(x) <  2.0f; }
__attribute__((noinline)) int k_acosh_le_2(float x)      { return acoshf(x) <= 2.0f; }
__attribute__((noinline)) int k_acosh_gt_0(float x)      { return acoshf(x) >  0.0f; }
__attribute__((noinline)) int k_acosh_eq_0(float x)      { return acoshf(x) == 0.0f; }
__attribute__((noinline)) int k_acosh_lt_0(float x)      { return acoshf(x) <  0.0f; }
__attribute__((noinline)) int k_acosh_eq_inf(float x)    { return acoshf(x) == INFINITY; }
__attribute__((noinline)) int k_acosh_not_le_2(float x)  { return !(acoshf(x) <= 2.0f); }
__attribute__((noinline)) int k_acosh_ge_trap1(float x)  { return acoshf(x) >= 53.20505142211914f; } /* 0x4254d1f9! */
__attribute__((noinline)) int k_acosh_ge_trap2(float x)  { return acoshf(x) >= 66.17682647705078f; } /* 0x42845a89! */
__attribute__((noinline)) int k_acosh_le_tmd(float x)    { return acoshf(x) <= 43.572391510009766f; } /* 0x422e4a21! */

__attribute__((noinline)) int k_bench_acosh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) int k_bench_acosh_gt0_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) > 0.0f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_acosh_lt_2(float x);
extern int k_acosh_le_2(float x);
extern int k_acosh_gt_0(float x);
extern int k_acosh_eq_0(float x);
extern int k_acosh_lt_0(float x);
extern int k_acosh_eq_inf(float x);
extern int k_acosh_not_le_2(float x);
extern int k_acosh_ge_trap1(float x);
extern int k_acosh_ge_trap2(float x);
extern int k_acosh_le_tmd(float x);
extern int k_bench_acosh_asif(const float *a, int n);
extern int k_bench_acosh_gt0_asif(const float *a, int n);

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
    const float t1 = asif_mc_u2f(0x4254d1f9u);
    const float t2 = asif_mc_u2f(0x42845a89u);
    const float tm = asif_mc_u2f(0x422e4a21u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_acoshf_cr(x);
        int r0 = (a <  2.0f),     g0 = k_acosh_lt_2(x);
        int r1 = (a <= 2.0f),     g1 = k_acosh_le_2(x);
        int r2 = (a >  0.0f),     g2 = k_acosh_gt_0(x);
        int r3 = (a == 0.0f),     g3 = k_acosh_eq_0(x);
        int r4 = (a <  0.0f),     g4 = k_acosh_lt_0(x);
        int r5 = (a == INFINITY), g5 = k_acosh_eq_inf(x);
        int r6 = !(a <= 2.0f),    g6 = k_acosh_not_le_2(x);
        int r7 = (a >= t1),       g7 = k_acosh_ge_trap1(x);
        int r8 = (a >= t2),       g8 = k_acosh_ge_trap2(x);
        int r9 = (a <= tm),       g9 = k_acosh_le_tmd(x);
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

__attribute__((noinline)) static int bench_acosh_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) static int bench_acosh_gt0_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acoshf(a[i]) > 0.0f);
    return c;
}

int main(void) {
    if (asif_mc_f2u(53.20505142211914f) != 0x4254d1f9u ||
        asif_mc_f2u(66.17682647705078f) != 0x42845a89u ||
        asif_mc_f2u(43.572391510009766f) != 0x422e4a21u) {
        fprintf(stderr, "trap constant bit mismatch!\n");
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
    printf("as-if-acosh exhaustive 2^32 x 10 kernels (42.95B checks): errs=%llu (%.2fs)\n",
           (unsigned long long)total_errs, sweep_s);
    if (total_errs != 0) return 1;

    const int N = 65536;
    const int TRIALS = 15;
    float *buf = (float *)malloc((size_t)N * sizeof(float));
    uint32_t rng = 0x13579BDFu;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf[i] = 1.0f + 10.0f * u;
    }

    int c0_b = bench_acosh_base(buf, N), c0_o = k_bench_acosh_asif(buf, N);
    int c1_b = bench_acosh_gt0_base(buf, N), c1_o = k_bench_acosh_gt0_asif(buf, N);
    if (c0_b != c0_o || c1_b != c1_o) {
        fprintf(stderr, "FAIL bench count mismatch!\n");
        free(buf); return 1;
    }

    double tb0[15], to0[15], tb1[15], to1[15];
    volatile int sink = 0;
    for (int t = 0; t < TRIALS; ++t) {
        uint64_t a0 = now_ns(); sink ^= bench_acosh_base(buf, N); uint64_t a1 = now_ns();
        uint64_t b0 = now_ns(); sink ^= k_bench_acosh_asif(buf, N); uint64_t b1 = now_ns();
        uint64_t c0 = now_ns(); sink ^= bench_acosh_gt0_base(buf, N); uint64_t c1 = now_ns();
        uint64_t d0 = now_ns(); sink ^= k_bench_acosh_gt0_asif(buf, N); uint64_t d1 = now_ns();
        tb0[t] = (double)(a1 - a0) / (double)N;
        to0[t] = (double)(b1 - b0) / (double)N;
        tb1[t] = (double)(c1 - c0) / (double)N;
        to1[t] = (double)(d1 - d0) / (double)N;
    }
    qsort(tb0, TRIALS, sizeof(double), cmp_double);
    qsort(to0, TRIALS, sizeof(double), cmp_double);
    qsort(tb1, TRIALS, sizeof(double), cmp_double);
    qsort(to1, TRIALS, sizeof(double), cmp_double);
    printf("bench acosh(x)<2.0: base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb0[TRIALS/2], to0[TRIALS/2], tb0[TRIALS/2] / to0[TRIALS/2], c0_o);
    printf("bench acosh(x)>0.0: base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb1[TRIALS/2], to1[TRIALS/2], tb1[TRIALS/2] / to1[TRIALS/2], c1_o);
    free(buf);
    (void)sink;
    return 0;
}

#endif
