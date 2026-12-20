/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-asin-acos` Pass (`llvm/AsinAcos.h`).
 *
 * Compiles 10 real C functions (covering `asinf` monotone & `acosf` antitone,
 * ordered OLT/OLE/OGT/OGE/OEQ/ONE, unordered `!(acosf(x) <= C)` / `asinf(x) != C`,
 * exact domain guards `|x| > 1 -> NaN`, signed zeros, AND both binary64 double-rounding
 * trap thresholds `0x3fc90fdb` and `0x3fc907b5`!) through
 * `opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-asin-acos),default<O3>"`,
 * sweeps ALL 2^32 binary32 inputs x 10 kernels = 42,949,672,960 checks (16 threads
 * on AMD Zen 5) against our 0-ULP pure-FP32 `as_if_asinf_cr` / `as_if_acosf_cr`
 * oracles, and benchmarks paired-block latency against stock glibc `asinf`/`acosf`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_asin_lt_1(float x)      { return asinf(x) <  1.0f; }
__attribute__((noinline)) int k_asin_le_0(float x)      { return asinf(x) <= 0.0f; }
__attribute__((noinline)) int k_asin_ge_05(float x)     { return asinf(x) >= 0.5f; }
__attribute__((noinline)) int k_asin_eq_pi2(float x)    { return asinf(x) == 1.57079637050628662109f; }
__attribute__((noinline)) int k_asin_ne_0(float x)      { return asinf(x) != 0.0f; } /* unordered UNE! */
__attribute__((noinline)) int k_acos_lt_1(float x)      { return acosf(x) <  1.0f; }
__attribute__((noinline)) int k_acos_ge_pi2(float x)    { return acosf(x) >= 1.57079637050628662109f; } /* trap #1 */
__attribute__((noinline)) int k_acos_eq_trap2(float x)  { return acosf(x) == 1.570547700f; } /* 0x3fc907b5 trap #2 */
__attribute__((noinline)) int k_acos_gt_2(float x)      { return acosf(x) >  2.0f; }
__attribute__((noinline)) int k_acos_not_le_1(float x)  { return !(acosf(x) <= 1.0f); } /* unordered UGT! */

__attribute__((noinline)) int k_bench_asin_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinf(a[i]) < 1.0f);
    return c;
}

__attribute__((noinline)) int k_bench_acos_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acosf(a[i]) < 1.0f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_asin_lt_1(float x);
extern int k_asin_le_0(float x);
extern int k_asin_ge_05(float x);
extern int k_asin_eq_pi2(float x);
extern int k_asin_ne_0(float x);
extern int k_acos_lt_1(float x);
extern int k_acos_ge_pi2(float x);
extern int k_acos_eq_trap2(float x);
extern int k_acos_gt_2(float x);
extern int k_acos_not_le_1(float x);
extern int k_bench_asin_asif(const float *a, int n);
extern int k_bench_acos_asif(const float *a, int n);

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
    const float pi2   = asif_mc_u2f(0x3fc90fdbu);
    const float trap2 = asif_mc_u2f(0x3fc907b5u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_asinf_cr(x);
        float c = as_if_acosf_cr(x);
        int r0 = (a <  1.0f),   g0 = k_asin_lt_1(x);
        int r1 = (a <= 0.0f),   g1 = k_asin_le_0(x);
        int r2 = (a >= 0.5f),   g2 = k_asin_ge_05(x);
        int r3 = (a == pi2),    g3 = k_asin_eq_pi2(x);
        int r4 = (a != 0.0f),   g4 = k_asin_ne_0(x);
        int r5 = (c <  1.0f),   g5 = k_acos_lt_1(x);
        int r6 = (c >= pi2),    g6 = k_acos_ge_pi2(x);
        int r7 = (c == trap2),  g7 = k_acos_eq_trap2(x);
        int r8 = (c >  2.0f),   g8 = k_acos_gt_2(x);
        int r9 = !(c <= 1.0f),  g9 = k_acos_not_le_1(x);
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

__attribute__((noinline)) static int bench_asin_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (asinf(a[i]) < 1.0f);
    return c;
}

__attribute__((noinline)) static int bench_acos_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (acosf(a[i]) < 1.0f);
    return c;
}

int main(void) {
    /* Confirm 1.570547700f matches exact 0x3fc907b5u bit pattern */
    if (asif_mc_f2u(1.570547700f) != 0x3fc907b5u) {
        fprintf(stderr, "trap2 bit mismatch: 0x%08x\n", asif_mc_f2u(1.570547700f));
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
        jobs[i].errs = 0;
        jobs[i].first_u = 0;
        jobs[i].first_k = -1;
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
    printf("as-if-asin-acos exhaustive 2^32 x 10 kernels (42.95B checks): errs=%llu (%.2fs)\n",
           (unsigned long long)total_errs, sweep_s);
    if (total_errs != 0) return 1;

    /* Paired-block latency benchmark (65,536 inputs spanning [-1.2, +1.2]) */
    const int N = 65536;
    const int TRIALS = 15;
    float *buf = (float *)malloc((size_t)N * sizeof(float));
    uint32_t rng = 0x12345678u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -1.2f + 2.4f * ((float)(rng >> 8) / 16777216.0f);
    }

    int ca_b = bench_asin_base(buf, N), ca_o = k_bench_asin_asif(buf, N);
    int cc_b = bench_acos_base(buf, N), cc_o = k_bench_acos_asif(buf, N);
    if (ca_b != ca_o || cc_b != cc_o) {
        fprintf(stderr, "FAIL bench count mismatch: asin %d vs %d, acos %d vs %d\n",
                ca_b, ca_o, cc_b, cc_o);
        free(buf);
        return 1;
    }

    double tb_asin[15], to_asin[15], tb_acos[15], to_acos[15];
    volatile int sink = 0;
    for (int t = 0; t < TRIALS; ++t) {
        uint64_t a0 = now_ns(); sink ^= bench_asin_base(buf, N); uint64_t a1 = now_ns();
        uint64_t b0 = now_ns(); sink ^= k_bench_asin_asif(buf, N); uint64_t b1 = now_ns();
        uint64_t c0 = now_ns(); sink ^= bench_acos_base(buf, N); uint64_t c1 = now_ns();
        uint64_t d0 = now_ns(); sink ^= k_bench_acos_asif(buf, N); uint64_t d1 = now_ns();
        tb_asin[t] = (double)(a1 - a0) / (double)N;
        to_asin[t] = (double)(b1 - b0) / (double)N;
        tb_acos[t] = (double)(c1 - c0) / (double)N;
        to_acos[t] = (double)(d1 - d0) / (double)N;
    }
    qsort(tb_asin, TRIALS, sizeof(double), cmp_double);
    qsort(to_asin, TRIALS, sizeof(double), cmp_double);
    qsort(tb_acos, TRIALS, sizeof(double), cmp_double);
    qsort(to_acos, TRIALS, sizeof(double), cmp_double);
    printf("bench asin(x)<1.0 : base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_asin[TRIALS/2], to_asin[TRIALS/2], tb_asin[TRIALS/2] / to_asin[TRIALS/2], ca_o);
    printf("bench acos(x)<1.0 : base=%.4f ns/el  as-if=%.4f ns/el  speedup=%.2fx  (count=%d)\n",
           tb_acos[TRIALS/2], to_acos[TRIALS/2], tb_acos[TRIALS/2] / to_acos[TRIALS/2], cc_o);
    free(buf);
    (void)sink;
    return 0;
}

#endif
