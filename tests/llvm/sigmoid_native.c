/*
 * Exhaustive All-2^32 Hardware Differential Test & Paired-Block Benchmark
 * for the LLVM 23 `as-if-sigmoid` Pass (`llvm/Sigmoid.h`).
 *
 * Compiles 8 real C functions (covering composite `1.0f / (1.0f + expf(-x))`
 * across OGT, OGE, OLT, OLE, OEQ saturation plateau == 1.0f, OEQ underflow == 0.0f,
 * ONE, AND direct 0-ULP `sigmoidf_cr` calls!) through
 * `opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-sigmoid),default<O3>"`,
 * sweeps ALL 2^32 binary32 inputs across all 8 kernels = 34,359,738,368 checks
 * (16 threads on AMD Zen 5), and benchmarks paired-block latency vs stock glibc!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>

#ifdef BUILD_KERNELS

extern float sigmoidf_cr(float x) __attribute__((const));

__attribute__((noinline)) int k_sig_gt_half(float x)  { return (1.0f / (1.0f + expf(-x))) >  0.5f; }
__attribute__((noinline)) int k_sig_ge_08(float x)    { return (1.0f / (1.0f + expf(-x))) >= 0.8f; }
__attribute__((noinline)) int k_sig_lt_025(float x)   { return (1.0f / (1.0f + expf(-x))) <  0.25f; }
__attribute__((noinline)) int k_sig_le_01(float x)    { return (1.0f / (1.0f + expf(-x))) <= 0.1f; }
__attribute__((noinline)) int k_sig_eq_one(float x)   { return (1.0f / (1.0f + expf(-x))) == 1.0f; }
__attribute__((noinline)) int k_sig_eq_zero(float x)  { return (1.0f / (1.0f + expf(-x))) == 0.0f; }
__attribute__((noinline)) int k_sig_ne_half(float x)  { return (1.0f / (1.0f + expf(-x))) != 0.5f; }
__attribute__((noinline)) int k_sig_cr_ge_075(float x){ return sigmoidf_cr(x) >= 0.75f; }

__attribute__((noinline)) int k_bench_sig_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) > 0.5f);
    return c;
}

__attribute__((noinline)) int k_bench_sig08_asif(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) >= 0.8f);
    return c;
}

#else

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_cr.h"

extern int k_sig_gt_half(float x);
extern int k_sig_ge_08(float x);
extern int k_sig_lt_025(float x);
extern int k_sig_le_01(float x);
extern int k_sig_eq_one(float x);
extern int k_sig_eq_zero(float x);
extern int k_sig_ne_half(float x);
extern int k_sig_cr_ge_075(float x);
extern int k_bench_sig_asif(const float *a, int n);
extern int k_bench_sig08_asif(const float *a, int n);

/* Provide symbol in case anything wasn't folded (pass must eliminate all calls!) */
float sigmoidf_cr(float x) { return as_if_sigmoidf_cr(x); }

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
        float sc = 1.0f / (1.0f + expf(-x));
        float sr = as_if_sigmoidf_cr(x);
        int r0 = (sc >  0.5f),  g0 = k_sig_gt_half(x);
        int r1 = (sc >= 0.8f),  g1 = k_sig_ge_08(x);
        int r2 = (sc <  0.25f), g2 = k_sig_lt_025(x);
        int r3 = (sc <= 0.1f),  g3 = k_sig_le_01(x);
        int r4 = (sc == 1.0f),  g4 = k_sig_eq_one(x);
        int r5 = (sc == 0.0f),  g5 = k_sig_eq_zero(x);
        int r6 = (sc != 0.5f),  g6 = k_sig_ne_half(x);
        int r7 = (sr >= 0.75f), g7 = k_sig_cr_ge_075(x);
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

__attribute__((noinline)) static int k_bench_sig_stock(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) > 0.5f);
    return c;
}

__attribute__((noinline)) static int k_bench_sig08_stock(const float *a, int n) {
    int c = 0;
    for (int i = 0; i < n; ++i) c += ((1.0f / (1.0f + expf(-a[i]))) >= 0.8f);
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
    printf("as-if-sigmoid exhaustive all-2^32 x 8 kernels: %llu / 34,359,738,368 diffs (%.2f s) -> %s\n",
           (unsigned long long)total_errs, sweep_s, total_errs == 0 ? "PASS" : "FAIL");

    const int N = 1 << 18;
    float *arr = (float *)aligned_alloc(64, (size_t)N * sizeof(float));
    uint32_t rng = 0xDEADBEEFu;
    for (int i = 0; i < N; ++i) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        arr[i] = ((float)(int32_t)rng) * (8.0f / 2147483648.0f);
    }

    enum { REPS = 21 };
    double s_st[REPS], s_ai[REPS], s8_st[REPS], s8_ai[REPS];
    volatile int sink = 0;
    for (int r = 0; r < REPS; ++r) {
        uint64_t a = now_ns(); int c1 = k_bench_sig_stock(arr, N); uint64_t b = now_ns();
        s_st[r] = (double)(b - a) / N;
        a = now_ns(); int c2 = k_bench_sig_asif(arr, N); b = now_ns();
        s_ai[r] = (double)(b - a) / N;
        if (c1 != c2) { printf("BENCH COUNT MISMATCH sig05\n"); return 1; }
        sink ^= c1;

        a = now_ns(); int e1 = k_bench_sig08_stock(arr, N); b = now_ns();
        s8_st[r] = (double)(b - a) / N;
        a = now_ns(); int e2 = k_bench_sig08_asif(arr, N); b = now_ns();
        s8_ai[r] = (double)(b - a) / N;
        if (e1 != e2) { printf("BENCH COUNT MISMATCH sig08\n"); return 1; }
        sink ^= e1;
    }
    qsort(s_st, REPS, sizeof(double), cmp_double);
    qsort(s_ai, REPS, sizeof(double), cmp_double);
    qsort(s8_st, REPS, sizeof(double), cmp_double);
    qsort(s8_ai, REPS, sizeof(double), cmp_double);
    printf("Paired-block median (N=%d, %d reps, sink=%d):\n", N, REPS, (int)sink);
    printf("  sigmoid(x)>0.5 : stock=%.3f ns/el  as-if=%.4f ns/el  speedup=%.1fx\n",
           s_st[REPS/2], s_ai[REPS/2], s_st[REPS/2] / s_ai[REPS/2]);
    printf("  sigmoid(x)>=0.8: stock=%.3f ns/el  as-if=%.4f ns/el  speedup=%.1fx\n",
           s8_st[REPS/2], s8_ai[REPS/2], s8_st[REPS/2] / s8_ai[REPS/2]);
    free(arr);
    return total_errs == 0 ? 0 : 1;
}
#endif
