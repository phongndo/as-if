/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-rcbrt` Pass (`llvm/Rcbrt.h`).
 *
 * Compiles 10 C kernels covering `rcbrtf(x)` (two antitone branches across ±0.0f,
 * exact signed-zero pole separation!) and `erfcinvf(x)` (antitone on [0, 2],
 * poles ±0 -> +Inf, 2 -> -Inf, NaN outside [0, 2]), sweeps ALL 2^32 x 10 =
 * 42,949,672,960 checks against 0-ULP pure-FP32 `as_if_rcbrtf_cr` /
 * `as_if_erfcinvf_cr`, and benchmarks latency!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float rcbrtf(float) __attribute__((const));
extern float erfcinvf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_rc_lt_1(float x)       { return rcbrtf(x) <  1.0f; }
__attribute__((noinline)) int k_rc_gt_0(float x)       { return rcbrtf(x) >  0.0f; }
__attribute__((noinline)) int k_rc_lt_0(float x)       { return rcbrtf(x) <  0.0f; }
__attribute__((noinline)) int k_rc_le_neg1(float x)    { return rcbrtf(x) <= -1.0f; }
__attribute__((noinline)) int k_rc_not_ge_half(float x){ return !(rcbrtf(x) >= 0.5f); }
__attribute__((noinline)) int k_ec_gt_1(float x)       { return erfcinvf(x) >  1.0f; }
__attribute__((noinline)) int k_ec_lt_neg1(float x)    { return erfcinvf(x) < -1.0f; }
__attribute__((noinline)) int k_ec_eq_0(float x)       { return erfcinvf(x) == 0.0f; }
__attribute__((noinline)) int k_ec_eq_pinf(float x)    { return erfcinvf(x) == __builtin_inff(); }
__attribute__((noinline)) int k_ec_not_le_half(float x){ return !(erfcinvf(x) <= 0.5f); }

__attribute__((noinline)) int k_bench_rc_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (rcbrtf(a[i]) < 1.0f); return c;
}
__attribute__((noinline)) int k_bench_ec_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (erfcinvf(a[i]) > 1.0f); return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_rc_lt_1(float x);
extern int k_rc_gt_0(float x);
extern int k_rc_lt_0(float x);
extern int k_rc_le_neg1(float x);
extern int k_rc_not_ge_half(float x);
extern int k_ec_gt_1(float x);
extern int k_ec_lt_neg1(float x);
extern int k_ec_eq_0(float x);
extern int k_ec_eq_pinf(float x);
extern int k_ec_not_le_half(float x);
extern int k_bench_rc_asif(const float *a, int n);
extern int k_bench_ec_asif(const float *a, int n);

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
        float rc = as_if_rcbrtf_cr(x);
        float ec = as_if_erfcinvf_cr(x);
        int r0 = (rc <  1.0f),   g0 = k_rc_lt_1(x);
        int r1 = (rc >  0.0f),   g1 = k_rc_gt_0(x);
        int r2 = (rc <  0.0f),   g2 = k_rc_lt_0(x);
        int r3 = (rc <= -1.0f),  g3 = k_rc_le_neg1(x);
        int r4 = !(rc >= 0.5f),  g4 = k_rc_not_ge_half(x);
        int r5 = (ec >  1.0f),   g5 = k_ec_gt_1(x);
        int r6 = (ec < -1.0f),   g6 = k_ec_lt_neg1(x);
        int r7 = (ec == 0.0f),   g7 = k_ec_eq_0(x);
        int r8 = (ec == pinf),   g8 = k_ec_eq_pinf(x);
        int r9 = !(ec <= 0.5f),  g9 = k_ec_not_le_half(x);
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

__attribute__((noinline)) static int bench_rc_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_rcbrtf_cr(a[i]) < 1.0f); return c;
}
__attribute__((noinline)) static int bench_ec_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_erfcinvf_cr(a[i]) > 1.0f); return c;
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
    printf("rcbrt-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");
    if (total_errs != 0) return 1;

    enum { N = 1048576, TRIALS = 15 };
    float *buf_r = (float *)aligned_alloc(64, N * sizeof(float));
    float *buf_e = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0x4cb40001u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf_r[i] = -8.0f + (16.0f * (float)(rng >> 8) / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        buf_e[i] = 0.0001f + (1.9998f * (float)(rng >> 8) / 16777216.0f);
    }
    double tr_as[TRIALS], tr_cr[TRIALS], te_as[TRIALS], te_cr[TRIALS];
    volatile int cr = 0, ce = 0;
    for (int tr = 0; tr < TRIALS; ++tr) {
        uint64_t a0 = now_ns(); cr = k_bench_rc_asif(buf_r, N); tr_as[tr] = (double)(now_ns() - a0) / (double)N;
        uint64_t b0 = now_ns(); cr = bench_rc_cr(buf_r, N);     tr_cr[tr] = (double)(now_ns() - b0) / (double)N;
        uint64_t c0 = now_ns(); ce = k_bench_ec_asif(buf_e, N); te_as[tr] = (double)(now_ns() - c0) / (double)N;
        uint64_t d0 = now_ns(); ce = bench_ec_cr(buf_e, N);     te_cr[tr] = (double)(now_ns() - d0) / (double)N;
    }
    qsort(tr_as, TRIALS, sizeof(double), cmp_double);
    qsort(tr_cr, TRIALS, sizeof(double), cmp_double);
    qsort(te_as, TRIALS, sizeof(double), cmp_double);
    qsort(te_cr, TRIALS, sizeof(double), cmp_double);
    printf("  bench rcbrtf(x)<1.0f  : as-if=%.4f ns/el vs cr_scalar=%.4f ns/el (%.2fx speedup, count=%d)\n",
           tr_as[TRIALS / 2], tr_cr[TRIALS / 2], tr_cr[TRIALS / 2] / tr_as[TRIALS / 2], (int)cr);
    printf("  bench erfcinvf(x)>1.0f: as-if=%.4f ns/el vs cr_scalar=%.4f ns/el (%.2fx speedup, count=%d)\n",
           te_as[TRIALS / 2], te_cr[TRIALS / 2], te_cr[TRIALS / 2] / te_as[TRIALS / 2], (int)ce);
    free(buf_r); free(buf_e);
    return 0;
}
#endif
