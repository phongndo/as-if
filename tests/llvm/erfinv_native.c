/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-erfinv` Pass (`llvm/ErfInv.h`).
 *
 * Compiles 10 C kernels covering `erfinvf(x)` (domain [-1, 1], poles ±1 -> ±Inf)
 * and `normcdfinvf(p)` / `ndtrif(p)` (domain [0, 1], poles ±0 -> -Inf, 1 -> +Inf),
 * sweeps ALL 2^32 x 10 = 42,949,672,960 checks against 0-ULP pure-FP32
 * `as_if_erfinvf_cr` / `as_if_normcdfinvf_cr`, and benchmarks latency!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

extern float erfinvf(float) __attribute__((const));
extern float normcdfinvf(float) __attribute__((const));

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_ei_gt_1(float x)       { return erfinvf(x) >  1.0f; }
__attribute__((noinline)) int k_ei_lt_neg1(float x)    { return erfinvf(x) < -1.0f; }
__attribute__((noinline)) int k_ei_eq_0(float x)       { return erfinvf(x) == 0.0f; }
__attribute__((noinline)) int k_ei_eq_pinf(float x)    { return erfinvf(x) == __builtin_inff(); }
__attribute__((noinline)) int k_ei_not_le_half(float x){ return !(erfinvf(x) <= 0.5f); }
__attribute__((noinline)) int k_ni_lt_neg2(float p)    { return normcdfinvf(p) < -2.0f; }
__attribute__((noinline)) int k_ni_gt_196(float p)     { return normcdfinvf(p) >  1.96f; }
__attribute__((noinline)) int k_ni_eq_0(float p)       { return normcdfinvf(p) == 0.0f; }
__attribute__((noinline)) int k_ni_eq_ninf(float p)    { return normcdfinvf(p) == -__builtin_inff(); }
__attribute__((noinline)) int k_ni_not_ge_1(float p)   { return !(normcdfinvf(p) >= 1.0f); }

__attribute__((noinline)) int k_bench_ei_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (erfinvf(a[i]) > 1.0f); return c;
}
__attribute__((noinline)) int k_bench_ni_asif(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (normcdfinvf(a[i]) > 1.96f); return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_ei_gt_1(float x);
extern int k_ei_lt_neg1(float x);
extern int k_ei_eq_0(float x);
extern int k_ei_eq_pinf(float x);
extern int k_ei_not_le_half(float x);
extern int k_ni_lt_neg2(float p);
extern int k_ni_gt_196(float p);
extern int k_ni_eq_0(float p);
extern int k_ni_eq_ninf(float p);
extern int k_ni_not_ge_1(float p);
extern int k_bench_ei_asif(const float *a, int n);
extern int k_bench_ni_asif(const float *a, int n);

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
        float ei = as_if_erfinvf_cr(x);
        float ni = as_if_normcdfinvf_cr(x);
        int r0 = (ei >  1.0f),   g0 = k_ei_gt_1(x);
        int r1 = (ei < -1.0f),   g1 = k_ei_lt_neg1(x);
        int r2 = (ei == 0.0f),   g2 = k_ei_eq_0(x);
        int r3 = (ei == pinf),   g3 = k_ei_eq_pinf(x);
        int r4 = !(ei <= 0.5f),  g4 = k_ei_not_le_half(x);
        int r5 = (ni < -2.0f),   g5 = k_ni_lt_neg2(x);
        int r6 = (ni >  1.96f),  g6 = k_ni_gt_196(x);
        int r7 = (ni == 0.0f),   g7 = k_ni_eq_0(x);
        int r8 = (ni == -pinf),  g8 = k_ni_eq_ninf(x);
        int r9 = !(ni >= 1.0f),  g9 = k_ni_not_ge_1(x);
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

__attribute__((noinline)) static int bench_ei_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_erfinvf_cr(a[i]) > 1.0f); return c;
}
__attribute__((noinline)) static int bench_ni_cr(const float *a, int n) {
    int c = 0; for (int i = 0; i < n; ++i) c += (as_if_normcdfinvf_cr(a[i]) > 1.96f); return c;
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
    printf("erfinv-native: %llu / 42,949,672,960 diffs (10 kernels x all 2^32, %.2f s) %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");
    if (total_errs != 0) return 1;

    enum { N = 1048576, TRIALS = 15 };
    float *buf_e = (float *)aligned_alloc(64, N * sizeof(float));
    float *buf_n = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0xe4f10001u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        buf_e[i] = -0.9999f + (1.9998f * (float)(rng >> 8) / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        buf_n[i] = 0.0001f + (0.9998f * (float)(rng >> 8) / 16777216.0f);
    }
    double te_as[TRIALS], te_cr[TRIALS], tn_as[TRIALS], tn_cr[TRIALS];
    volatile int ce = 0, cn = 0;
    for (int tr = 0; tr < TRIALS; ++tr) {
        uint64_t a0 = now_ns(); ce = k_bench_ei_asif(buf_e, N); te_as[tr] = (double)(now_ns() - a0) / (double)N;
        uint64_t b0 = now_ns(); ce = bench_ei_cr(buf_e, N);     te_cr[tr] = (double)(now_ns() - b0) / (double)N;
        uint64_t c0 = now_ns(); cn = k_bench_ni_asif(buf_n, N); tn_as[tr] = (double)(now_ns() - c0) / (double)N;
        uint64_t d0 = now_ns(); cn = bench_ni_cr(buf_n, N);     tn_cr[tr] = (double)(now_ns() - d0) / (double)N;
    }
    qsort(te_as, TRIALS, sizeof(double), cmp_double);
    qsort(te_cr, TRIALS, sizeof(double), cmp_double);
    qsort(tn_as, TRIALS, sizeof(double), cmp_double);
    qsort(tn_cr, TRIALS, sizeof(double), cmp_double);
    printf("  bench erfinvf(x)>1.0f     : as-if=%.4f ns/el vs cr_scalar=%.4f ns/el (%.2fx speedup, count=%d)\n",
           te_as[TRIALS / 2], te_cr[TRIALS / 2], te_cr[TRIALS / 2] / te_as[TRIALS / 2], (int)ce);
    printf("  bench normcdfinvf(p)>1.96f: as-if=%.4f ns/el vs cr_scalar=%.4f ns/el (%.2fx speedup, count=%d)\n",
           tn_as[TRIALS / 2], tn_cr[TRIALS / 2], tn_cr[TRIALS / 2] / tn_as[TRIALS / 2], (int)cn);
    free(buf_e); free(buf_n);
    return 0;
}
#endif
