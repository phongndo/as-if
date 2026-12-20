/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-bessel-k` Pass (`llvm/BesselK.h`).
 *
 * Sweeps ALL 2^32 x 10 = 42,949,672,960 checks across K0, K1, K0e, K1e
 * (covering OLT, OLE, OGT, OGE, non-positive false fold, -0.0f=+Inf, x<0=NaN,
 * unordered negation) against 0-ULP pure-FP32 `as_if_{k0,k1,k0e,k1e}f_cr`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float cyl_bessel_k0f(float) __attribute__((const));
extern float cyl_bessel_k1f(float) __attribute__((const));
extern float cyl_bessel_k0ef(float) __attribute__((const));
extern float cyl_bessel_k1ef(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_k0_lt_1(float x)        { return cyl_bessel_k0f(x)  <  1.0f; }
__attribute__((noinline)) int k_k0_lt_0(float x)        { return cyl_bessel_k0f(x)  <  0.0f; }
__attribute__((noinline)) int k_k0_gt_2(float x)        { return cyl_bessel_k0f(x)  >  2.0f; }
__attribute__((noinline)) int k_k1_lt_0p5(float x)      { return cyl_bessel_k1f(x)  <  0.5f; }
__attribute__((noinline)) int k_k1_ge_1(float x)        { return cyl_bessel_k1f(x)  >= 1.0f; }
__attribute__((noinline)) int k_k0e_lt_0p5(float x)     { return cyl_bessel_k0ef(x) <  0.5f; }
__attribute__((noinline)) int k_k0e_le_0p25(float x)    { return cyl_bessel_k0ef(x) <= 0.25f; }
__attribute__((noinline)) int k_k1e_lt_1(float x)       { return cyl_bessel_k1ef(x) <  1.0f; }
__attribute__((noinline)) int k_k1e_gt_0p5(float x)     { return cyl_bessel_k1ef(x) >  0.5f; }
__attribute__((noinline)) int k_k0e_not_ge_half(float x){ return !(cyl_bessel_k0ef(x) >= 0.5f); }

__attribute__((noinline)) int k_bench_k0_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (cyl_bessel_k0f(a[i]) < 1.0f); return c;
}
__attribute__((noinline)) int k_bench_k1e_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (cyl_bessel_k1ef(a[i]) < 1.0f); return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_k0_lt_1(float x);
extern int k_k0_lt_0(float x);
extern int k_k0_gt_2(float x);
extern int k_k1_lt_0p5(float x);
extern int k_k1_ge_1(float x);
extern int k_k0e_lt_0p5(float x);
extern int k_k0e_le_0p25(float x);
extern int k_k1e_lt_1(float x);
extern int k_k1e_gt_0p5(float x);
extern int k_k0e_not_ge_half(float x);
extern int k_bench_k0_asif(const float *a, int n);
extern int k_bench_k1e_asif(const float *a, int n);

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
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x   = asif_mc_u2f((uint32_t)u);
        float v0  = as_if_k0f_cr(x);
        float v1  = as_if_k1f_cr(x);
        float v0e = as_if_k0ef_cr(x);
        float v1e = as_if_k1ef_cr(x);
        int r0 = (v0  <  1.0f),   g0 = k_k0_lt_1(x);
        int r1 = (v0  <  0.0f),   g1 = k_k0_lt_0(x);
        int r2 = (v0  >  2.0f),   g2 = k_k0_gt_2(x);
        int r3 = (v1  <  0.5f),   g3 = k_k1_lt_0p5(x);
        int r4 = (v1  >= 1.0f),   g4 = k_k1_ge_1(x);
        int r5 = (v0e <  0.5f),   g5 = k_k0e_lt_0p5(x);
        int r6 = (v0e <= 0.25f),  g6 = k_k0e_le_0p25(x);
        int r7 = (v1e <  1.0f),   g7 = k_k1e_lt_1(x);
        int r8 = (v1e >  0.5f),   g8 = k_k1e_gt_0p5(x);
        int r9 = !(v0e >= 0.5f),  g9 = k_k0e_not_ge_half(x);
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

__attribute__((noinline)) static int bench_k0_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_k0f_cr(a[i]) < 1.0f); return c;
}
__attribute__((noinline)) static int bench_k1e_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_k1ef_cr(a[i]) < 1.0f); return c;
}

int main(void) {
    enum { NT = 16 };
    pthread_t th[NT]; Job jobs[NT];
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
        if (jobs[t].errs && total_errs == 0) {
            fprintf(stderr, "FAIL: first diff at u=0x%08x kernel=%d\n",
                    jobs[t].first_u, jobs[t].first_k);
        }
        total_errs += jobs[t].errs;
    }
    double sweep_s = (double)(now_ns() - t0) / 1e9;
    printf("besselk-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");
    if (total_errs != 0) return 1;

    enum { N = 1048576, TRIALS = 15 };
    float *buf = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0xbe55e142u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = 0.05f + (8.0f * (float)(rng >> 8) / 16777216.0f);
    }
    double t0_as[TRIALS], t0_cr[TRIALS], te_as[TRIALS], te_cr[TRIALS];
    int c1 = 0, c2 = 0, c3 = 0, c4 = 0;
    for (int tr = 0; tr < TRIALS; ++tr) {
        uint64_t a0 = now_ns(); c1 = k_bench_k0_asif(buf, N);  uint64_t a1 = now_ns();
        c2 = bench_k0_cr(buf, N);                              uint64_t a2 = now_ns();
        c3 = k_bench_k1e_asif(buf, N);                         uint64_t a3 = now_ns();
        c4 = bench_k1e_cr(buf, N);                             uint64_t a4 = now_ns();
        t0_as[tr] = (double)(a1 - a0) / (double)N;
        t0_cr[tr] = (double)(a2 - a1) / (double)N;
        te_as[tr] = (double)(a3 - a2) / (double)N;
        te_cr[tr] = (double)(a4 - a3) / (double)N;
    }
    qsort(t0_as, TRIALS, sizeof(double), cmp_double);
    qsort(t0_cr, TRIALS, sizeof(double), cmp_double);
    qsort(te_as, TRIALS, sizeof(double), cmp_double);
    qsort(te_cr, TRIALS, sizeof(double), cmp_double);
    printf("  k0f(x)<1.0f : as-if=%.4f ns/el | cr=%.4f ns/el (%.2fx speedup, cnt=%d/%d)\n",
           t0_as[TRIALS/2], t0_cr[TRIALS/2], t0_cr[TRIALS/2] / t0_as[TRIALS/2], c1, c2);
    printf("  k1ef(x)<1.0f: as-if=%.4f ns/el | cr=%.4f ns/el (%.2fx speedup, cnt=%d/%d)\n",
           te_as[TRIALS/2], te_cr[TRIALS/2], te_cr[TRIALS/2] / te_as[TRIALS/2], c3, c4);
    free(buf);
    return (c1 == c2 && c3 == c4) ? 0 : 1;
}
#endif
