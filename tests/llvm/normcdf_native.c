/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-normcdf` Pass (`llvm/NormCdf.h`).
 *
 * Compiles 10 C kernels (including BOTH genuine IEEE-754 binary64 double-rounding
 * trap thresholds at `0.5f` for `normcdff(0x33a06c99)` and `normcdff(0xb3206c99)`!)
 * through `as-if-normcdf`, sweeps ALL 2^32 x 10 = 42,949,672,960 checks against
 * 0-ULP `as_if_normcdff_cr` / `as_if_erfcxf_cr`, and benchmarks latency vs glibc!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float normcdff(float) __attribute__((const));
extern float erfcxf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_nc_gt_half(float x)    { return normcdff(x) >  0.5f; }
__attribute__((noinline)) int k_nc_lt_half(float x)    { return normcdff(x) <  0.5f; }
__attribute__((noinline)) int k_nc_eq_1(float x)       { return normcdff(x) == 1.0f; }
__attribute__((noinline)) int k_nc_gt_95(float x)      { return normcdff(x) >  0.95f; }
__attribute__((noinline)) int k_nc_not_le_05(float x)  { return !(normcdff(x) <= 0.05f); }
__attribute__((noinline)) int k_ex_lt_half(float x)    { return erfcxf(x) <  0.5f; }
__attribute__((noinline)) int k_ex_ge_1(float x)       { return erfcxf(x) >= 1.0f; }
__attribute__((noinline)) int k_ex_eq_inf(float x)     { return erfcxf(x) == __builtin_inff(); }
__attribute__((noinline)) int k_ex_lt_0(float x)       { return erfcxf(x) <  0.0f; }
__attribute__((noinline)) int k_ex_not_gt_half(float x){ return !(erfcxf(x) > 0.5f); }

__attribute__((noinline)) int k_bench_nc_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (normcdff(a[i]) > 0.95f); return c;
}
__attribute__((noinline)) int k_bench_ex_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (erfcxf(a[i]) < 0.5f); return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_nc_gt_half(float x);
extern int k_nc_lt_half(float x);
extern int k_nc_eq_1(float x);
extern int k_nc_gt_95(float x);
extern int k_nc_not_le_05(float x);
extern int k_ex_lt_half(float x);
extern int k_ex_ge_1(float x);
extern int k_ex_eq_inf(float x);
extern int k_ex_lt_0(float x);
extern int k_ex_not_gt_half(float x);
extern int k_bench_nc_asif(const float *a, int n);
extern int k_bench_ex_asif(const float *a, int n);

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
        float nc = as_if_normcdff_cr(x);
        float ex = as_if_erfcxf_cr(x);
        int r0 = (nc >  0.5f),   g0 = k_nc_gt_half(x);
        int r1 = (nc <  0.5f),   g1 = k_nc_lt_half(x);
        int r2 = (nc == 1.0f),   g2 = k_nc_eq_1(x);
        int r3 = (nc >  0.95f),  g3 = k_nc_gt_95(x);
        int r4 = !(nc <= 0.05f), g4 = k_nc_not_le_05(x);
        int r5 = (ex <  0.5f),   g5 = k_ex_lt_half(x);
        int r6 = (ex >= 1.0f),   g6 = k_ex_ge_1(x);
        int r7 = (ex == pinf),   g7 = k_ex_eq_inf(x);
        int r8 = (ex <  0.0f),   g8 = k_ex_lt_0(x);
        int r9 = !(ex > 0.5f),   g9 = k_ex_not_gt_half(x);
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

__attribute__((noinline)) static int bench_nc_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((0.5f * erfcf(-a[i] * 0.7071067811865475f)) > 0.95f);
    return c;
}
__attribute__((noinline)) static int bench_ex_base(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((expf(a[i] * a[i]) * erfcf(a[i])) < 0.5f);
    return c;
}

int main(void) {
    enum { NT = 16 };
    pthread_t th[NT]; Job jobs[NT];
    uint64_t chunk = (1ULL << 32) / NT;
    uint64_t t0 = now_ns();
    for (int i = 0; i < NT; ++i) {
        jobs[i] = (Job){ (uint64_t)i * chunk, (uint64_t)(i + 1) * chunk, 0, 0, -1 };
        pthread_create(&th[i], NULL, worker, &jobs[i]);
    }
    uint64_t total_errs = 0; uint32_t first_u = 0; int first_k = -1;
    for (int i = 0; i < NT; ++i) {
        pthread_join(th[i], NULL);
        if (jobs[i].errs && total_errs == 0) { first_u = jobs[i].first_u; first_k = jobs[i].first_k; }
        total_errs += jobs[i].errs;
    }
    double sec = (double)(now_ns() - t0) * 1e-9;
    printf("normcdf-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s)",
           (unsigned long long)total_errs, sec);
    if (total_errs) { printf(" FIRST_BAD k=%d u=0x%08x FAIL\n", first_k, first_u); return 1; }
    printf(" PASS\n");

    enum { N = 1 << 20, REPS = 15 };
    float *ax = (float *)malloc(N * sizeof(float));
    uint32_t rng = 0x73d1a4b9u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        ax[i] = -3.0f + 9.0f * u;
    }
    int c0 = k_bench_nc_asif(ax, N), r0 = bench_nc_base(ax, N);
    int c1 = k_bench_ex_asif(ax, N), r1 = bench_ex_base(ax, N);
    if (c0 != r0 || c1 != r1) {
        fprintf(stderr, "BENCH COUNT MISMATCH (%d vs %d, %d vs %d)\n", c0, r0, c1, r1); return 1;
    }

    double ta0[REPS], tb0[REPS], ta1[REPS], tb1[REPS];
    for (int r = 0; r < REPS; ++r) {
        uint64_t s0 = now_ns(); (void)k_bench_nc_asif(ax, N); uint64_t s1 = now_ns();
        (void)bench_nc_base(ax, N); uint64_t s2 = now_ns();
        (void)k_bench_ex_asif(ax, N); uint64_t s3 = now_ns();
        (void)bench_ex_base(ax, N); uint64_t s4 = now_ns();
        ta0[r] = (double)(s1-s0)/N; tb0[r] = (double)(s2-s1)/N;
        ta1[r] = (double)(s3-s2)/N; tb1[r] = (double)(s4-s3)/N;
    }
    qsort(ta0, REPS, sizeof(double), cmp_double); qsort(tb0, REPS, sizeof(double), cmp_double);
    qsort(ta1, REPS, sizeof(double), cmp_double); qsort(tb1, REPS, sizeof(double), cmp_double);
    printf("  bench normcdff(x)>0.95f: as-if=%.4f ns/el vs glibc=%.4f ns/el (%.2fx speedup, count=%d)\n",
           ta0[REPS/2], tb0[REPS/2], tb0[REPS/2]/ta0[REPS/2], c0);
    printf("  bench erfcxf(x)<0.5f   : as-if=%.4f ns/el vs glibc=%.4f ns/el (%.2fx speedup, count=%d)\n",
           ta1[REPS/2], tb1[REPS/2], tb1[REPS/2]/ta1[REPS/2], c1);
    free(ax);
    return 0;
}
#endif
