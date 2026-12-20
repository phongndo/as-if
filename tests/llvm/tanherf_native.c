/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-tanh-erf` Pass (`llvm/TanhErf.h`).
 *
 * Compiles 8 real C functions (covering OLT, OLE, OGT, OGE, OEQ saturation
 * plateau, ONE, ULT, and negative thresholds across both `tanhf` and `erff`)
 * through `opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-tanh-erf),default<O3>"`,
 * sweeps ALL 2^32 binary32 inputs across all 8 kernels = 34,359,738,368 checks
 * (16 threads on AMD Zen 5) against our 0-ULP pure-FP32 oracle, and benchmarks
 * paired-block latency against stock glibc `tanhf` / `erff`!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

__attribute__((noinline)) int k_tanh_lt_half(float x)  { return tanhf(x) <  0.5f; }
__attribute__((noinline)) int k_tanh_eq_one(float x)   { return tanhf(x) == 1.0f; }
__attribute__((noinline)) int k_tanh_le_m075(float x)  { return tanhf(x) <= -0.75f; }
__attribute__((noinline)) int k_tanh_ge_zero(float x)  { return tanhf(x) >= 0.0f; }
__attribute__((noinline)) int k_erf_gt_095(float x)    { return erff(x)  >  0.95f; }
__attribute__((noinline)) int k_erf_eq_one(float x)    { return erff(x)  == 1.0f; }
__attribute__((noinline)) int k_erf_ne_zero(float x)   { return erff(x)  != 0.0f; }
__attribute__((noinline)) int k_erf_lt_m05(float x)    { return erff(x)  <  -0.5f; }

__attribute__((noinline)) int k_bench_tanh_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (tanhf(a[i]) < 0.5f);
    return c;
}

__attribute__((noinline)) int k_bench_erf_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erff(a[i]) > 0.95f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_tanh_lt_half(float x);
extern int k_tanh_eq_one(float x);
extern int k_tanh_le_m075(float x);
extern int k_tanh_ge_zero(float x);
extern int k_erf_gt_095(float x);
extern int k_erf_eq_one(float x);
extern int k_erf_ne_zero(float x);
extern int k_erf_lt_m05(float x);
extern int k_bench_tanh_asif(const float *a, int n);
extern int k_bench_erf_asif(const float *a, int n);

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
    uint64_t start;
    uint64_t end;
    uint64_t errs;
    uint32_t first_u;
    int first_k;
} Job;

static void *worker(void *arg) {
    Job *j = (Job *)arg;
    uint64_t errs = 0;
    for (uint64_t u = j->start; u < j->end; ++u) {
        float x = asif_mc_u2f((uint32_t)u);
        float th = as_if_tanhf_cr(x);
        float ef = as_if_erff_cr(x);
        int r0 = (th <  0.5f),   g0 = k_tanh_lt_half(x);
        int r1 = (th == 1.0f),   g1 = k_tanh_eq_one(x);
        int r2 = (th <= -0.75f), g2 = k_tanh_le_m075(x);
        int r3 = (th >= 0.0f),   g3 = k_tanh_ge_zero(x);
        int r4 = (ef >  0.95f),  g4 = k_erf_gt_095(x);
        int r5 = (ef == 1.0f),   g5 = k_erf_eq_one(x);
        int r6 = (ef != 0.0f),   g6 = k_erf_ne_zero(x);
        int r7 = (ef <  -0.5f),  g7 = k_erf_lt_m05(x);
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

__attribute__((noinline)) static int k_bench_tanh_stock(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (tanhf(a[i]) < 0.5f);
    return c;
}

__attribute__((noinline)) static int k_bench_erf_stock(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += (erff(a[i]) > 0.95f);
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
        if (jobs[t].errs && total_errs == 0) {
            printf("FAIL first_u=0x%08x kernel=%d\n", jobs[t].first_u, jobs[t].first_k);
        }
        total_errs += jobs[t].errs;
    }
    double sweep_s = (double)(now_ns() - t0) * 1e-9;
    printf("as-if-tanh-erf exhaustive all-2^32 x 8 kernels: %llu / 34,359,738,368 diffs (%.2f s) -> %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");

    /* Paired-block throughput benchmark on N = 262,144 elements */
    const int N = 1 << 18;
    float *arr = (float *)aligned_alloc(64, (size_t)N * sizeof(float));
    uint32_t rng = 0xCAFEBABEu;
    for (int i = 0; i < N; ++i) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        arr[i] = ((float)(rng & 0xffffffu) / 16777216.0f) * 8.0f - 4.0f;
    }
    enum { TRIALS = 15 };
    double ta_th[TRIALS], ts_th[TRIALS], ta_ef[TRIALS], ts_ef[TRIALS];
    int c1 = 0, c2 = 0, c3 = 0, c4 = 0;
    for (int tr = 0; tr < TRIALS; ++tr) {
        uint64_t s0 = now_ns(); c1 = k_bench_tanh_asif(arr, N);
        uint64_t s1 = now_ns(); c2 = k_bench_tanh_stock(arr, N);
        uint64_t s2 = now_ns(); c3 = k_bench_erf_asif(arr, N);
        uint64_t s3 = now_ns(); c4 = k_bench_erf_stock(arr, N);
        uint64_t s4 = now_ns();
        ta_th[tr] = (double)(s1 - s0) / (double)N;
        ts_th[tr] = (double)(s2 - s1) / (double)N;
        ta_ef[tr] = (double)(s3 - s2) / (double)N;
        ts_ef[tr] = (double)(s4 - s3) / (double)N;
    }
    qsort(ta_th, TRIALS, sizeof(double), cmp_double);
    qsort(ts_th, TRIALS, sizeof(double), cmp_double);
    qsort(ta_ef, TRIALS, sizeof(double), cmp_double);
    qsort(ts_ef, TRIALS, sizeof(double), cmp_double);
    printf("  tanhf(x) < 0.5f : as-if=%.4f ns/el vs glibc=%.4f ns/el -> %.2fx speedup (cnt %d==%d)\n",
           ta_th[TRIALS/2], ts_th[TRIALS/2], ts_th[TRIALS/2] / ta_th[TRIALS/2], c1, c2);
    printf("  erff(x)  > 0.95f: as-if=%.4f ns/el vs glibc=%.4f ns/el -> %.2fx speedup (cnt %d==%d)\n",
           ta_ef[TRIALS/2], ts_ef[TRIALS/2], ts_ef[TRIALS/2] / ta_ef[TRIALS/2], c3, c4);
    free(arr);
    return (total_errs == 0 && c1 == c2 && c3 == c4) ? 0 : 1;
}
#endif
