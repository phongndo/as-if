/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-atan` Pass (`llvm/Atan.h`).
 *
 * Compiles 8 real C functions (covering OLT, OLE, OGT, OGE, exact finite +pi/2
 * and -pi/2 saturation plateaus, ONE, and negative thresholds) through
 * `opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-atan),default<O3>"`,
 * sweeps ALL 2^32 binary32 inputs x 8 kernels = 34,359,738,368 checks (16 threads
 * on AMD Zen 5) against our 0-ULP pure-FP32 `as_if_atanf_cr` oracle, and benchmarks
 * paired-block latency against stock glibc `atanf`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_atan_lt_1(float x)     { return atanf(x) <  1.0f; }
__attribute__((noinline)) int k_atan_ge_pi4(float x)   { return atanf(x) >= 0.78539818525314331055f; }
__attribute__((noinline)) int k_atan_eq_pi2(float x)   { return atanf(x) == 1.57079637050628662109f; }
__attribute__((noinline)) int k_atan_eq_mpi2(float x)  { return atanf(x) == -1.57079637050628662109f; }
__attribute__((noinline)) int k_atan_le_m05(float x)   { return atanf(x) <= -0.5f; }
__attribute__((noinline)) int k_atan_gt_0(float x)     { return atanf(x) >  0.0f; }
__attribute__((noinline)) int k_atan_ne_0(float x)     { return atanf(x) != 0.0f; }
__attribute__((noinline)) int k_atan_gt_2(float x)     { return atanf(x) >  2.0f; }

__attribute__((noinline)) int k_bench_atan_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) < 1.0f);
    return c;
}

__attribute__((noinline)) int k_bench_atan_pi2_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) == 1.57079637050628662109f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_atan_lt_1(float x);
extern int k_atan_ge_pi4(float x);
extern int k_atan_eq_pi2(float x);
extern int k_atan_eq_mpi2(float x);
extern int k_atan_le_m05(float x);
extern int k_atan_gt_0(float x);
extern int k_atan_ne_0(float x);
extern int k_atan_gt_2(float x);
extern int k_bench_atan_asif(const float *a, int n);
extern int k_bench_atan_pi2_asif(const float *a, int n);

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
    const float pi4 = asif_mc_u2f(0x3f490fdbu);
    const float pi2 = asif_mc_u2f(0x3fc90fdbu);
    const float mpi2 = asif_mc_u2f(0xbfc90fdbu);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_atanf_cr(x);
        int r0 = (a <  1.0f), g0 = k_atan_lt_1(x);
        int r1 = (a >= pi4),  g1 = k_atan_ge_pi4(x);
        int r2 = (a == pi2),  g2 = k_atan_eq_pi2(x);
        int r3 = (a == mpi2), g3 = k_atan_eq_mpi2(x);
        int r4 = (a <= -0.5f),g4 = k_atan_le_m05(x);
        int r5 = (a >  0.0f), g5 = k_atan_gt_0(x);
        int r6 = (a != 0.0f), g6 = k_atan_ne_0(x);
        int r7 = (a >  2.0f), g7 = k_atan_gt_2(x);
        if ((r0 != g0) | (r1 != g1) | (r2 != g2) | (r3 != g3) |
            (r4 != g4) | (r5 != g5) | (r6 != g6) | (r7 != g7)) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0!=g0)?0:(r1!=g1)?1:(r2!=g2)?2:(r3!=g3)?3:(r4!=g4)?4:(r5!=g5)?5:(r6!=g6)?6:7;
            }
            ++errs;
        }
    }
    j->errs = errs;
    return NULL;
}

__attribute__((noinline)) static int k_bench_atan_stock(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) < 1.0f);
    return c;
}

__attribute__((noinline)) static int k_bench_atan_pi2_stock(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (atanf(a[i]) == 1.57079637050628662109f);
    return c;
}

int main(void) {
    enum { NT = 16 };
    pthread_t th[NT];
    Job jobs[NT];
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
        if (jobs[t].errs && total_errs == 0)
            printf("FAIL first_u=0x%08x kernel=%d\n", jobs[t].first_u, jobs[t].first_k);
        total_errs += jobs[t].errs;
    }
    double sweep_s = (double)(now_ns() - t0) * 1e-9;
    printf("as-if-atan exhaustive all-2^32 x 8 kernels: %llu / 34,359,738,368 diffs (%.2f s) -> %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");

    const int N = 1 << 18;
    float *arr = (float *)aligned_alloc(64, (size_t)N * sizeof(float));
    uint32_t rng = 0x12345678u;
    for (int i = 0; i < N; ++i) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        arr[i] = ((float)(int32_t)rng) * (10.0f / 2147483648.0f);
    }

    enum { REPS = 21 };
    double a_st[REPS], a_ai[REPS], p_st[REPS], p_ai[REPS];
    volatile int sink = 0;
    for (int r = 0; r < REPS; ++r) {
        uint64_t t1 = now_ns(); int c1 = k_bench_atan_stock(arr, N); uint64_t t2 = now_ns();
        a_st[r] = (double)(t2 - t1) / N;
        t1 = now_ns(); int c2 = k_bench_atan_asif(arr, N); t2 = now_ns();
        a_ai[r] = (double)(t2 - t1) / N;
        if (c1 != c2) { printf("BENCH MISMATCH atan<1\n"); return 1; }
        sink ^= c1;

        t1 = now_ns(); int e1 = k_bench_atan_pi2_stock(arr, N); t2 = now_ns();
        p_st[r] = (double)(t2 - t1) / N;
        t1 = now_ns(); int e2 = k_bench_atan_pi2_asif(arr, N); t2 = now_ns();
        p_ai[r] = (double)(t2 - t1) / N;
        if (e1 != e2) { printf("BENCH MISMATCH atan==pi/2\n"); return 1; }
        sink ^= e1;
    }
    qsort(a_st, REPS, sizeof(double), cmp_double);
    qsort(a_ai, REPS, sizeof(double), cmp_double);
    qsort(p_st, REPS, sizeof(double), cmp_double);
    qsort(p_ai, REPS, sizeof(double), cmp_double);
    printf("Paired-block median (N=%d, %d reps, sink=%d):\n", N, REPS, (int)sink);
    printf("  atanf(x)<1.0  : stock=%.3f ns/el  as-if=%.4f ns/el  speedup=%.1fx\n",
           a_st[REPS/2], a_ai[REPS/2], a_st[REPS/2] / a_ai[REPS/2]);
    printf("  atanf(x)==pi/2: stock=%.3f ns/el  as-if=%.4f ns/el  speedup=%.1fx\n",
           p_st[REPS/2], p_ai[REPS/2], p_st[REPS/2] / p_ai[REPS/2]);
    free(arr);
    return total_errs == 0 ? 0 : 1;
}
#endif
