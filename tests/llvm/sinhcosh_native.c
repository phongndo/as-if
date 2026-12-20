/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-sinh-cosh` Pass (`llvm/SinhCosh.h`).
 *
 * Compiles 10 real C functions (covering `sinhf` total monotone & `coshf`
 * symmetric even-unimodal `EvenMonotone`, ordered & unordered predicates,
 * 1.9B-float `coshf(x) == 1.0f` plateau, finite `+Inf` overflow plateau
 * `|x| >= 0x42b2d4fd`, AND binary64 double-rounding trap threshold `0x3a1285ff`!)
 * through `opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-sinh-cosh),default<O3>"`,
 * sweeps ALL 2^32 binary32 inputs x 10 kernels = 42,949,672,960 checks (16 threads
 * on AMD Zen 5) against our 0-ULP pure-FP32 `as_if_sinhf_cr` / `as_if_coshf_cr`
 * oracles, and benchmarks paired-block latency against stock glibc `sinhf`/`coshf`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_sinh_lt_2(float x)      { return sinhf(x) <  2.0f; }
__attribute__((noinline)) int k_sinh_ge_trap(float x)   { return sinhf(x) >= 5.589424982e-4f; } /* 0x3a1285ff! */
__attribute__((noinline)) int k_sinh_eq_inf(float x)    { return sinhf(x) == INFINITY; }
__attribute__((noinline)) int k_sinh_ne_0(float x)      { return sinhf(x) != 0.0f; } /* unordered UNE */
__attribute__((noinline)) int k_cosh_lt_2(float x)      { return coshf(x) <  2.0f; }
__attribute__((noinline)) int k_cosh_eq_1(float x)      { return coshf(x) == 1.0f; } /* 1.9B-float plateau */
__attribute__((noinline)) int k_cosh_eq_inf(float x)    { return coshf(x) == INFINITY; }
__attribute__((noinline)) int k_cosh_gt_10(float x)     { return coshf(x) >  10.0f; }
__attribute__((noinline)) int k_cosh_lt_1(float x)      { return coshf(x) <  1.0f; }
__attribute__((noinline)) int k_cosh_not_le_5(float x)  { return !(coshf(x) <= 5.0f); } /* unordered UGT */

__attribute__((noinline)) int k_bench_sinh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (sinhf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) int k_bench_cosh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (coshf(a[i]) < 2.0f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_sinh_lt_2(float x);
extern int k_sinh_ge_trap(float x);
extern int k_sinh_eq_inf(float x);
extern int k_sinh_ne_0(float x);
extern int k_cosh_lt_2(float x);
extern int k_cosh_eq_1(float x);
extern int k_cosh_eq_inf(float x);
extern int k_cosh_gt_10(float x);
extern int k_cosh_lt_1(float x);
extern int k_cosh_not_le_5(float x);
extern int k_bench_sinh_asif(const float *a, int n);
extern int k_bench_cosh_asif(const float *a, int n);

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
    const float trap = asif_mc_u2f(0x3a1285ffu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float s = as_if_sinhf_cr(x);
        float c = as_if_coshf_cr(x);
        int r0 = (s <  2.0f),    g0 = k_sinh_lt_2(x);
        int r1 = (s >= trap),    g1 = k_sinh_ge_trap(x);
        int r2 = (s == INFINITY),g2 = k_sinh_eq_inf(x);
        int r3 = (s != 0.0f),    g3 = k_sinh_ne_0(x);
        int r4 = (c <  2.0f),    g4 = k_cosh_lt_2(x);
        int r5 = (c == 1.0f),    g5 = k_cosh_eq_1(x);
        int r6 = (c == INFINITY),g6 = k_cosh_eq_inf(x);
        int r7 = (c >  10.0f),   g7 = k_cosh_gt_10(x);
        int r8 = (c <  1.0f),    g8 = k_cosh_lt_1(x);
        int r9 = !(c <= 5.0f),   g9 = k_cosh_not_le_5(x);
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

__attribute__((noinline)) static int bench_sinh_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (sinhf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) static int bench_cosh_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (coshf(a[i]) < 2.0f);
    return c;
}

int main(void) {
    if (asif_mc_f2u(5.589424982e-4f) != 0x3a1285ffu) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(5.589424982e-4f));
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
    printf("as-if-sinh-cosh exhaustive 2^32 x 10 kernels (42.95B checks): errs=%llu (%.2fs)\n",
           (unsigned long long)total_errs, sweep_s);
    if (total_errs != 0) return 1;

    const int N = 65536;
    const int TRIALS = 15;
    float *buf = (float *)malloc((size_t)N * sizeof(float));
    uint32_t rng = 0x24681357u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -6.0f + 12.0f * ((float)(rng >> 8) / 16777216.0f);
    }

    int cs_b = bench_sinh_base(buf, N), cs_o = k_bench_sinh_asif(buf, N);
    int cc_b = bench_cosh_base(buf, N), cc_o = k_bench_cosh_asif(buf, N);
    if (cs_b != cs_o || cc_b != cc_o) {
        fprintf(stderr, "FAIL bench count mismatch: sinh %d vs %d, cosh %d vs %d\n",
                cs_b, cs_o, cc_b, cc_o);
        free(buf); return 1;
    }

    double tb_s[15], to_s[15], tb_c[15], to_c[15];
    volatile int sink = 0;
    for (int t = 0; t < TRIALS; ++t) {
        uint64_t a0 = now_ns(); sink ^= bench_sinh_base(buf, N); uint64_t a1 = now_ns();
        uint64_t b0 = now_ns(); sink ^= k_bench_sinh_asif(buf, N); uint64_t b1 = now_ns();
        uint64_t c0 = now_ns(); sink ^= bench_cosh_base(buf, N); uint64_t c1 = now_ns();
        uint64_t d0 = now_ns(); sink ^= k_bench_cosh_asif(buf, N); uint64_t d1 = now_ns();
        tb_s[t] = (double)(a1 - a0) / (double)N;
        to_s[t] = (double)(b1 - b0) / (double)N;
        tb_c[t] = (double)(c1 - c0) / (double)N;
        to_c[t] = (double)(d1 - d0) / (double)N;
    }
    qsort(tb_s, TRIALS, sizeof(double), cmp_double);
    qsort(to_s, TRIALS, sizeof(double), cmp_double);
    qsort(tb_c, TRIALS, sizeof(double), cmp_double);
    qsort(to_c, TRIALS, sizeof(double), cmp_double);
    printf("bench sinh(x)<2.0 : base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_s[TRIALS/2], to_s[TRIALS/2], tb_s[TRIALS/2] / to_s[TRIALS/2], cs_o);
    printf("bench cosh(x)<2.0 : base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_c[TRIALS/2], to_c[TRIALS/2], tb_c[TRIALS/2] / to_c[TRIALS/2], cc_o);
    free(buf);
    (void)sink;
    return 0;
}

#endif
