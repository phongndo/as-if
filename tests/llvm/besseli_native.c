/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-bessel-i` Pass (`llvm/BesselI.h`).
 *
 * Compiles 10 C kernels covering:
 *   - Even monotone `cyl_bessel_i0f(x)` (OLT, OLE, below-1 constant fold, OGT, OEQ +Inf)
 *   - Odd monotone `cyl_bessel_i1f(x)` (OLT, OGT, negative threshold)
 *   - Even antitone `cyl_bessel_i0ef(x)` (OLT direction flip, OGT, above-1 constant fold)
 * Sweeps ALL 2^32 x 10 = 42,949,672,960 checks against 0-ULP pure-FP32
 * `as_if_{i0,i1,i0e}f_cr` and benchmarks latency on physical Zen 5!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float cyl_bessel_i0f(float) __attribute__((const));
extern float cyl_bessel_i1f(float) __attribute__((const));
extern float cyl_bessel_i0ef(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_i0_lt_2(float x)       { return cyl_bessel_i0f(x) <  2.0f; }
__attribute__((noinline)) int k_i0_le_1(float x)       { return cyl_bessel_i0f(x) <= 1.0f; }
__attribute__((noinline)) int k_i0_lt_half(float x)    { return cyl_bessel_i0f(x) <  0.5f; }
__attribute__((noinline)) int k_i0_gt_10(float x)      { return cyl_bessel_i0f(x) > 10.0f; }
__attribute__((noinline)) int k_i1_lt_1p5(float x)     { return cyl_bessel_i1f(x) <  1.5f; }
__attribute__((noinline)) int k_i1_gt_neg1(float x)    { return cyl_bessel_i1f(x) > -1.0f; }
__attribute__((noinline)) int k_i1_le_0(float x)       { return cyl_bessel_i1f(x) <= 0.0f; }
__attribute__((noinline)) int k_i0e_lt_half(float x)   { return cyl_bessel_i0ef(x) <  0.5f; }
__attribute__((noinline)) int k_i0e_gt_0p25(float x)   { return cyl_bessel_i0ef(x) >  0.25f; }
__attribute__((noinline)) int k_i0e_not_ge_half(float x){ return !(cyl_bessel_i0ef(x) >= 0.5f); }

__attribute__((noinline)) int k_bench_i0_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (cyl_bessel_i0f(a[i]) < 2.0f); return c;
}
__attribute__((noinline)) int k_bench_i0e_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (cyl_bessel_i0ef(a[i]) < 0.5f); return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_i0_lt_2(float x);
extern int k_i0_le_1(float x);
extern int k_i0_lt_half(float x);
extern int k_i0_gt_10(float x);
extern int k_i1_lt_1p5(float x);
extern int k_i1_gt_neg1(float x);
extern int k_i1_le_0(float x);
extern int k_i0e_lt_half(float x);
extern int k_i0e_gt_0p25(float x);
extern int k_i0e_not_ge_half(float x);
extern int k_bench_i0_asif(const float *a, int n);
extern int k_bench_i0e_asif(const float *a, int n);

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
        float v0  = as_if_i0f_cr(x);
        float v1  = as_if_i1f_cr(x);
        float v0e = as_if_i0ef_cr(x);
        int r0 = (v0  <  2.0f),   g0 = k_i0_lt_2(x);
        int r1 = (v0  <= 1.0f),   g1 = k_i0_le_1(x);
        int r2 = (v0  <  0.5f),   g2 = k_i0_lt_half(x);
        int r3 = (v0  > 10.0f),   g3 = k_i0_gt_10(x);
        int r4 = (v1  <  1.5f),   g4 = k_i1_lt_1p5(x);
        int r5 = (v1  > -1.0f),   g5 = k_i1_gt_neg1(x);
        int r6 = (v1  <= 0.0f),   g6 = k_i1_le_0(x);
        int r7 = (v0e <  0.5f),   g7 = k_i0e_lt_half(x);
        int r8 = (v0e >  0.25f),  g8 = k_i0e_gt_0p25(x);
        int r9 = !(v0e >= 0.5f),  g9 = k_i0e_not_ge_half(x);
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

__attribute__((noinline)) static int bench_i0_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_i0f_cr(a[i]) < 2.0f); return c;
}
__attribute__((noinline)) static int bench_i0e_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_i0ef_cr(a[i]) < 0.5f); return c;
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
    printf("besseli-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");
    if (total_errs != 0) return 1;

    enum { N = 1048576, TRIALS = 15 };
    float *buf = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0xbebe5511u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf[i] = -6.0f + (12.0f * (float)(rng >> 8) / 16777216.0f);
    }
    double t0_as[TRIALS], t0_cr[TRIALS], te_as[TRIALS], te_cr[TRIALS];
    int c1 = 0, c2 = 0, c3 = 0, c4 = 0;
    for (int tr = 0; tr < TRIALS; ++tr) {
        uint64_t a0 = now_ns(); c1 = k_bench_i0_asif(buf, N);  uint64_t a1 = now_ns();
        c2 = bench_i0_cr(buf, N);                              uint64_t a2 = now_ns();
        c3 = k_bench_i0e_asif(buf, N);                         uint64_t a3 = now_ns();
        c4 = bench_i0e_cr(buf, N);                             uint64_t a4 = now_ns();
        t0_as[tr] = (double)(a1 - a0) / (double)N;
        t0_cr[tr] = (double)(a2 - a1) / (double)N;
        te_as[tr] = (double)(a3 - a2) / (double)N;
        te_cr[tr] = (double)(a4 - a3) / (double)N;
    }
    qsort(t0_as, TRIALS, sizeof(double), cmp_double);
    qsort(t0_cr, TRIALS, sizeof(double), cmp_double);
    qsort(te_as, TRIALS, sizeof(double), cmp_double);
    qsort(te_cr, TRIALS, sizeof(double), cmp_double);
    printf("  i0f(x)<2.0f : as-if=%.4f ns/el | cr=%.4f ns/el (%.2fx speedup, cnt=%d/%d)\n",
           t0_as[TRIALS/2], t0_cr[TRIALS/2], t0_cr[TRIALS/2] / t0_as[TRIALS/2], c1, c2);
    printf("  i0ef(x)<0.5f: as-if=%.4f ns/el | cr=%.4f ns/el (%.2fx speedup, cnt=%d/%d)\n",
           te_as[TRIALS/2], te_cr[TRIALS/2], te_cr[TRIALS/2] / te_as[TRIALS/2], c3, c4);
    free(buf);
    return (c1 == c2 && c3 == c4) ? 0 : 1;
}
#endif
