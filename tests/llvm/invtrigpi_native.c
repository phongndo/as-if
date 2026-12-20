/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-inv-trigpi` Pass (`llvm/InvTrigPi.h`).
 *
 * Compiles 12 C kernels (including the genuine IEEE-754 binary64 double-rounding
 * trap threshold `0x3e70d331` at `x = ±0x3f693531` for `atanpif`!) through
 * `as-if-inv-trigpi`, sweeps ALL 2^32 x 12 = 51,539,607,552 checks against 0-ULP
 * `as_if_asinpif_cr`, `as_if_acospif_cr`, `as_if_atanpif_cr`, and benchmarks
 * latency vs stock glibc C23 `asinpif`/`acospif`/`atanpif`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float asinpif(float) __attribute__((const));
extern float acospif(float) __attribute__((const));
extern float atanpif(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_asinpi_lt_q(float x)      { return asinpif(x) <  0.25f; }
__attribute__((noinline)) int k_asinpi_eq_half(float x)   { return asinpif(x) == 0.5f; }
__attribute__((noinline)) int k_asinpi_not_le_0(float x)  { return !(asinpif(x) <= 0.0f); }
__attribute__((noinline)) int k_acospi_lt_q(float x)      { return acospif(x) <  0.25f; }
__attribute__((noinline)) int k_acospi_ge_half(float x)   { return acospif(x) >= 0.5f; }
__attribute__((noinline)) int k_acospi_eq_1(float x)      { return acospif(x) == 1.0f; }
__attribute__((noinline)) int k_acospi_not_le_q(float x)  { return !(acospif(x) <= 0.25f); }
__attribute__((noinline)) int k_atanpi_lt_q(float x)      { return atanpif(x) <  0.25f; }
__attribute__((noinline)) int k_atanpi_eq_half(float x)   { return atanpif(x) == 0.5f; }
__attribute__((noinline)) int k_atanpi_gt_half(float x)   { return atanpif(x) >  0.5f; }
__attribute__((noinline)) int k_atanpi_le_trap(float x)   { return atanpif(x) <= 0x1.e1a662p-3f; } /* 0x3e70d331! */
__attribute__((noinline)) int k_atanpi_ne_0(float x)      { return atanpif(x) != 0.0f; }

__attribute__((noinline)) int k_bench_asinpi_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (asinpif(a[i]) < 0.25f); return c;
}
__attribute__((noinline)) int k_bench_acospi_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (acospif(a[i]) < 0.25f); return c;
}
__attribute__((noinline)) int k_bench_atanpi_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (atanpif(a[i]) < 0.25f); return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_asinpi_lt_q(float x);
extern int k_asinpi_eq_half(float x);
extern int k_asinpi_not_le_0(float x);
extern int k_acospi_lt_q(float x);
extern int k_acospi_ge_half(float x);
extern int k_acospi_eq_1(float x);
extern int k_acospi_not_le_q(float x);
extern int k_atanpi_lt_q(float x);
extern int k_atanpi_eq_half(float x);
extern int k_atanpi_gt_half(float x);
extern int k_atanpi_le_trap(float x);
extern int k_atanpi_ne_0(float x);
extern int k_bench_asinpi_asif(const float *a, int n);
extern int k_bench_acospi_asif(const float *a, int n);
extern int k_bench_atanpi_asif(const float *a, int n);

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
    const float trap = asif_mc_u2f(0x3e70d331u);
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float a = as_if_asinpif_cr(x);
        float c = as_if_acospif_cr(x);
        float t = as_if_atanpif_cr(x);
        int r0  = (a <  0.25f),   g0  = k_asinpi_lt_q(x);
        int r1  = (a == 0.5f),    g1  = k_asinpi_eq_half(x);
        int r2  = !(a <= 0.0f),   g2  = k_asinpi_not_le_0(x);
        int r3  = (c <  0.25f),   g3  = k_acospi_lt_q(x);
        int r4  = (c >= 0.5f),    g4  = k_acospi_ge_half(x);
        int r5  = (c == 1.0f),    g5  = k_acospi_eq_1(x);
        int r6  = !(c <= 0.25f),  g6  = k_acospi_not_le_q(x);
        int r7  = (t <  0.25f),   g7  = k_atanpi_lt_q(x);
        int r8  = (t == 0.5f),    g8  = k_atanpi_eq_half(x);
        int r9  = (t >  0.5f),    g9  = k_atanpi_gt_half(x);
        int r10 = (t <= trap),    g10 = k_atanpi_le_trap(x);
        int r11 = (t != 0.0f),    g11 = k_atanpi_ne_0(x);
        if (r0 != g0 || r1 != g1 || r2 != g2 || r3 != g3 || r4 != g4 || r5 != g5 ||
            r6 != g6 || r7 != g7 || r8 != g8 || r9 != g9 || r10 != g10 || r11 != g11) {
            if (errs == 0) {
                j->first_u = (uint32_t)u;
                j->first_k = (r0!=g0)?0:(r1!=g1)?1:(r2!=g2)?2:(r3!=g3)?3:(r4!=g4)?4:(r5!=g5)?5:
                             (r6!=g6)?6:(r7!=g7)?7:(r8!=g8)?8:(r9!=g9)?9:(r10!=g10)?10:11;
            }
            ++errs;
        }
    }
    j->errs = errs;
    return NULL;
}

__attribute__((noinline)) static int bench_asinpi_base(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (asinpif(a[i]) < 0.25f); return c;
}
__attribute__((noinline)) static int bench_acospi_base(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (acospif(a[i]) < 0.25f); return c;
}
__attribute__((noinline)) static int bench_atanpi_base(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (atanpif(a[i]) < 0.25f); return c;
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
    printf("invtrigpi-native: %llu / 51,539,607,552 diffs (12 kernels x all 2^32, %.2f s)",
           (unsigned long long)total_errs, sec);
    if (total_errs) { printf(" FIRST_BAD k=%d u=0x%08x FAIL\n", first_k, first_u); return 1; }
    printf(" PASS\n");

    enum { N = 1 << 20, REPS = 15 };
    float *au = (float *)malloc(N * sizeof(float));
    float *at = (float *)malloc(N * sizeof(float));
    uint32_t rng = 0x3b8e4c19u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        float u = (float)(rng >> 8) * (1.0f / 16777216.0f);
        au[i] = -0.99f + 1.98f * u;
        at[i] = -10.0f + 20.0f * u;
    }
    int c0 = k_bench_asinpi_asif(au, N), r0 = bench_asinpi_base(au, N);
    int c1 = k_bench_acospi_asif(au, N), r1 = bench_acospi_base(au, N);
    int c2 = k_bench_atanpi_asif(at, N), r2 = bench_atanpi_base(at, N);
    if (c0 != r0 || c1 != r1 || c2 != r2) {
        fprintf(stderr, "BENCH COUNT MISMATCH\n"); return 1;
    }

    double ta0[REPS], tb0[REPS], ta1[REPS], tb1[REPS], ta2[REPS], tb2[REPS];
    for (int r = 0; r < REPS; ++r) {
        uint64_t s0 = now_ns(); (void)k_bench_asinpi_asif(au, N); uint64_t s1 = now_ns();
        (void)bench_asinpi_base(au, N); uint64_t s2 = now_ns();
        (void)k_bench_acospi_asif(au, N); uint64_t s3 = now_ns();
        (void)bench_acospi_base(au, N); uint64_t s4 = now_ns();
        (void)k_bench_atanpi_asif(at, N); uint64_t s5 = now_ns();
        (void)bench_atanpi_base(at, N); uint64_t s6 = now_ns();
        ta0[r] = (double)(s1-s0)/N; tb0[r] = (double)(s2-s1)/N;
        ta1[r] = (double)(s3-s2)/N; tb1[r] = (double)(s4-s3)/N;
        ta2[r] = (double)(s5-s4)/N; tb2[r] = (double)(s6-s5)/N;
    }
    qsort(ta0, REPS, sizeof(double), cmp_double); qsort(tb0, REPS, sizeof(double), cmp_double);
    qsort(ta1, REPS, sizeof(double), cmp_double); qsort(tb1, REPS, sizeof(double), cmp_double);
    qsort(ta2, REPS, sizeof(double), cmp_double); qsort(tb2, REPS, sizeof(double), cmp_double);
    printf("  bench asinpif(x)<0.25f: as-if=%.4f ns/el vs glibc=%.4f ns/el (%.2fx speedup, count=%d)\n",
           ta0[REPS/2], tb0[REPS/2], tb0[REPS/2]/ta0[REPS/2], c0);
    printf("  bench acospif(x)<0.25f: as-if=%.4f ns/el vs glibc=%.4f ns/el (%.2fx speedup, count=%d)\n",
           ta1[REPS/2], tb1[REPS/2], tb1[REPS/2]/ta1[REPS/2], c1);
    printf("  bench atanpif(x)<0.25f: as-if=%.4f ns/el vs glibc=%.4f ns/el (%.2fx speedup, count=%d)\n",
           ta2[REPS/2], tb2[REPS/2], tb2[REPS/2]/ta2[REPS/2], c2);
    free(au); free(at);
    return 0;
}
#endif
