/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-asinh-atanh` Pass (`llvm/AsinhAtanh.h`).
 *
 * Compiles 10 real C functions (covering `asinhf` total monotone, the 130-digit
 * binary64 double-rounding trap threshold `0x418f034b`, `atanhf` surjective
 * `PoleDomainMonotone` poles `== +Inf` / `== -Inf` / `< +Inf`, ordered &
 * unordered predicates, and out-of-domain `|x| > 1` NaN propagation) through
 * `opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-asinh-atanh),default<O3>"`,
 * sweeps ALL 2^32 binary32 inputs x 10 kernels = 42,949,672,960 checks (16 threads
 * on AMD Zen 5) against our 0-ULP pure-FP32 `as_if_asinhf_cr` / `as_if_atanhf_cr`
 * oracles, and benchmarks paired-block latency against stock glibc `asinhf`/`atanhf`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_asinh_lt_2(float x)      { return asinhf(x) <  2.0f; }
__attribute__((noinline)) int k_asinh_ge_trap(float x)   { return asinhf(x) >= 17.87660789489746f; } /* 0x418f034b! */
__attribute__((noinline)) int k_asinh_eq_inf(float x)    { return asinhf(x) == INFINITY; }
__attribute__((noinline)) int k_asinh_ne_0(float x)      { return asinhf(x) != 0.0f; } /* unordered UNE */
__attribute__((noinline)) int k_atanh_lt_2(float x)      { return atanhf(x) <  2.0f; }
__attribute__((noinline)) int k_atanh_eq_pinf(float x)   { return atanhf(x) == INFINITY; }
__attribute__((noinline)) int k_atanh_eq_ninf(float x)   { return atanhf(x) == -INFINITY; }
__attribute__((noinline)) int k_atanh_lt_pinf(float x)   { return atanhf(x) <  INFINITY; }
__attribute__((noinline)) int k_atanh_gt_half(float x)   { return atanhf(x) >  0.5f; }
__attribute__((noinline)) int k_atanh_not_le_1(float x)  { return !(atanhf(x) <= 1.0f); } /* unordered UGT */

__attribute__((noinline)) int k_bench_asinh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinhf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) int k_bench_atanh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanhf(a[i]) < 2.0f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_asinh_lt_2(float x);
extern int k_asinh_ge_trap(float x);
extern int k_asinh_eq_inf(float x);
extern int k_asinh_ne_0(float x);
extern int k_atanh_lt_2(float x);
extern int k_atanh_eq_pinf(float x);
extern int k_atanh_eq_ninf(float x);
extern int k_atanh_lt_pinf(float x);
extern int k_atanh_gt_half(float x);
extern int k_atanh_not_le_1(float x);
extern int k_bench_asinh_asif(const float *a, int n);
extern int k_bench_atanh_asif(const float *a, int n);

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
    const float trap = asif_mc_u2f(0x418f034bu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_asinhf_cr(x);
        float t = as_if_atanhf_cr(x);
        int r0 = (a <  2.0f),     g0 = k_asinh_lt_2(x);
        int r1 = (a >= trap),     g1 = k_asinh_ge_trap(x);
        int r2 = (a == INFINITY), g2 = k_asinh_eq_inf(x);
        int r3 = (a != 0.0f),     g3 = k_asinh_ne_0(x);
        int r4 = (t <  2.0f),     g4 = k_atanh_lt_2(x);
        int r5 = (t == INFINITY), g5 = k_atanh_eq_pinf(x);
        int r6 = (t == -INFINITY),g6 = k_atanh_eq_ninf(x);
        int r7 = (t <  INFINITY), g7 = k_atanh_lt_pinf(x);
        int r8 = (t >  0.5f),     g8 = k_atanh_gt_half(x);
        int r9 = !(t <= 1.0f),    g9 = k_atanh_not_le_1(x);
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

__attribute__((noinline)) static int bench_asinh_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinhf(a[i]) < 2.0f);
    return c;
}

__attribute__((noinline)) static int bench_atanh_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanhf(a[i]) < 2.0f);
    return c;
}

int main(void) {
    if (asif_mc_f2u(17.87660789489746f) != 0x418f034bu) {
        fprintf(stderr, "trap bit mismatch: 0x%08x\n", asif_mc_f2u(17.87660789489746f));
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
    printf("as-if-asinh-atanh exhaustive 2^32 x 10 kernels (42.95B checks): errs=%llu (%.2fs)\n",
           (unsigned long long)total_errs, sweep_s);
    if (total_errs != 0) return 1;

    const int N = 65536;
    const int TRIALS = 15;
    float *buf_a = (float *)malloc((size_t)N * sizeof(float));
    float *buf_t = (float *)malloc((size_t)N * sizeof(float));
    uint32_t rng = 0x13579BDFu;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) / 16777216.0f;
        buf_a[i] = -10.0f + 20.0f * u;
        buf_t[i] = -0.99f + 1.98f * u;
    }

    int ca_b = bench_asinh_base(buf_a, N), ca_o = k_bench_asinh_asif(buf_a, N);
    int ct_b = bench_atanh_base(buf_t, N), ct_o = k_bench_atanh_asif(buf_t, N);
    if (ca_b != ca_o || ct_b != ct_o) {
        fprintf(stderr, "FAIL bench count mismatch: asinh %d vs %d, atanh %d vs %d\n",
                ca_b, ca_o, ct_b, ct_o);
        free(buf_a); free(buf_t); return 1;
    }

    double tb_a[15], to_a[15], tb_t[15], to_t[15];
    volatile int sink = 0;
    for (int t = 0; t < TRIALS; ++t) {
        uint64_t a0 = now_ns(); sink ^= bench_asinh_base(buf_a, N); uint64_t a1 = now_ns();
        uint64_t b0 = now_ns(); sink ^= k_bench_asinh_asif(buf_a, N); uint64_t b1 = now_ns();
        uint64_t c0 = now_ns(); sink ^= bench_atanh_base(buf_t, N); uint64_t c1 = now_ns();
        uint64_t d0 = now_ns(); sink ^= k_bench_atanh_asif(buf_t, N); uint64_t d1 = now_ns();
        tb_a[t] = (double)(a1 - a0) / (double)N;
        to_a[t] = (double)(b1 - b0) / (double)N;
        tb_t[t] = (double)(c1 - c0) / (double)N;
        to_t[t] = (double)(d1 - d0) / (double)N;
    }
    qsort(tb_a, TRIALS, sizeof(double), cmp_double);
    qsort(to_a, TRIALS, sizeof(double), cmp_double);
    qsort(tb_t, TRIALS, sizeof(double), cmp_double);
    qsort(to_t, TRIALS, sizeof(double), cmp_double);
    printf("bench asinh(x)<2.0: base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_a[TRIALS/2], to_a[TRIALS/2], tb_a[TRIALS/2] / to_a[TRIALS/2], ca_o);
    printf("bench atanh(x)<2.0: base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_t[TRIALS/2], to_t[TRIALS/2], tb_t[TRIALS/2] / to_t[TRIALS/2], ct_o);
    free(buf_a); free(buf_t);
    (void)sink;
    return 0;
}

#endif
