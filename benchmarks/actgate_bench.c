#define _GNU_SOURCE
/* Exhaustive all-2^32 binary32 accuracy audit + paired-block Zen 5 benchmark
 * for as-if-actgate (sigmoid, tanh, erf) vs stock Clang 23 and AVX-512 libmvec. */
#include "clock.h"
#include <immintrin.h>
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void stock_llvm_sigf_gt08(const float *, uint8_t *, size_t);
extern void opt_llvm_sigf_gt08(const float *, uint8_t *, size_t);
extern void stock_llvm_tanhf_gt05(const float *, uint8_t *, size_t);
extern void opt_llvm_tanhf_gt05(const float *, uint8_t *, size_t);
extern void stock_llvm_erff_gt05(const float *, uint8_t *, size_t);
extern void opt_llvm_erff_gt05(const float *, uint8_t *, size_t);

extern void stock_llvm_sig_gt08(const double *, uint8_t *, size_t);
extern void opt_llvm_sig_gt08(const double *, uint8_t *, size_t);
extern void stock_llvm_tanh_gt05(const double *, uint8_t *, size_t);
extern void opt_llvm_tanh_gt05(const double *, uint8_t *, size_t);
extern void stock_llvm_erf_gt05(const double *, uint8_t *, size_t);
extern void opt_llvm_erf_gt05(const double *, uint8_t *, size_t);

extern __m512 _ZGVeN16v_expf(__m512);
extern __m512 _ZGVeN16v_tanhf(__m512);
extern __m512 _ZGVeN16v_erff(__m512);
extern __m512d _ZGVeN8v_exp(__m512d);
extern __m512d _ZGVeN8v_tanh(__m512d);
extern __m512d _ZGVeN8v_erf(__m512d);

static inline uint64_t splitmix64(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline double u01(uint64_t *s) {
    return (double)(splitmix64(s) >> 11) * (1.0 / (double)(1ULL << 53));
}

static void libmvec_sigf_gt08(const float *x, uint8_t *out, size_t n) {
    __m512 one = _mm512_set1_ps(1.0f);
    __m512 thr = _mm512_set1_ps(0.8f);
    __m512 sgn = _mm512_set1_ps(-0.0f);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512 nx = _mm512_xor_ps(_mm512_loadu_ps(x + i), sgn);
        __m512 e = _ZGVeN16v_expf(nx);
        __m512 s = _mm512_div_ps(one, _mm512_add_ps(one, e));
        __mmask16 m = _mm512_cmp_ps_mask(s, thr, _CMP_GT_OQ);
        _mm_storeu_si128((__m128i *)(out + i), _mm_maskz_set1_epi8(m, 1));
    }
    for (; i < n; i++) out[i] = (uint8_t)((1.0f / (1.0f + expf(-x[i]))) > 0.8f);
}

static void libmvec_tanhf_gt05(const float *x, uint8_t *out, size_t n) {
    __m512 thr = _mm512_set1_ps(0.5f);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512 v = _ZGVeN16v_tanhf(_mm512_loadu_ps(x + i));
        __mmask16 m = _mm512_cmp_ps_mask(v, thr, _CMP_GT_OQ);
        _mm_storeu_si128((__m128i *)(out + i), _mm_maskz_set1_epi8(m, 1));
    }
    for (; i < n; i++) out[i] = (uint8_t)(tanhf(x[i]) > 0.5f);
}

static void libmvec_erff_gt05(const float *x, uint8_t *out, size_t n) {
    __m512 thr = _mm512_set1_ps(0.5f);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512 v = _ZGVeN16v_erff(_mm512_loadu_ps(x + i));
        __mmask16 m = _mm512_cmp_ps_mask(v, thr, _CMP_GT_OQ);
        _mm_storeu_si128((__m128i *)(out + i), _mm_maskz_set1_epi8(m, 1));
    }
    for (; i < n; i++) out[i] = (uint8_t)(erff(x[i]) > 0.5f);
}

static void libmvec_sig_gt08(const double *x, uint8_t *out, size_t n) {
    __m512d one = _mm512_set1_pd(1.0);
    __m512d thr = _mm512_set1_pd(0.8);
    __m512d sgn = _mm512_set1_pd(-0.0);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512d nx = _mm512_xor_pd(_mm512_loadu_pd(x + i), sgn);
        __m512d e = _ZGVeN8v_exp(nx);
        __m512d s = _mm512_div_pd(one, _mm512_add_pd(one, e));
        __mmask8 m = _mm512_cmp_pd_mask(s, thr, _CMP_GT_OQ);
        uint64_t b = (uint64_t)_mm_cvtsi128_si64(_mm_maskz_set1_epi8((__mmask16)m, 1));
        memcpy(out + i, &b, 8);
    }
    for (; i < n; i++) out[i] = (uint8_t)((1.0 / (1.0 + exp(-x[i]))) > 0.8);
}

static void libmvec_tanh_gt05(const double *x, uint8_t *out, size_t n) {
    __m512d thr = _mm512_set1_pd(0.5);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512d v = _ZGVeN8v_tanh(_mm512_loadu_pd(x + i));
        __mmask8 m = _mm512_cmp_pd_mask(v, thr, _CMP_GT_OQ);
        uint64_t b = (uint64_t)_mm_cvtsi128_si64(_mm_maskz_set1_epi8((__mmask16)m, 1));
        memcpy(out + i, &b, 8);
    }
    for (; i < n; i++) out[i] = (uint8_t)(tanh(x[i]) > 0.5);
}

static void libmvec_erf_gt05(const double *x, uint8_t *out, size_t n) {
    __m512d thr = _mm512_set1_pd(0.5);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512d v = _ZGVeN8v_erf(_mm512_loadu_pd(x + i));
        __mmask8 m = _mm512_cmp_pd_mask(v, thr, _CMP_GT_OQ);
        uint64_t b = (uint64_t)_mm_cvtsi128_si64(_mm_maskz_set1_epi8((__mmask16)m, 1));
        memcpy(out + i, &b, 8);
    }
    for (; i < n; i++) out[i] = (uint8_t)(erf(x[i]) > 0.5);
}

/* --- Multithreaded ALL-2^32 binary32 exhaustive sweep --- */
typedef struct {
    uint64_t lo, hi;
    uint64_t err_sig_cr, err_tanh_cr, err_erf_cr;
    uint64_t diff_sig_glibc, diff_tanh_glibc, diff_erf_glibc;
    uint64_t diff_sig_mvec, diff_tanh_mvec, diff_erf_mvec;
} SweepArg;

static void *sweep_worker(void *p) {
    SweepArg *a = (SweepArg *)p;
    enum { CHUNK = 4096 };
    float xs[CHUNK];
    uint8_t o_opt[CHUNK], o_ref[CHUNK], o_mv[CHUNK];
    for (uint64_t base = a->lo; base < a->hi; base += CHUNK) {
        size_t n = (size_t)((a->hi - base < CHUNK) ? (a->hi - base) : CHUNK);
        for (size_t i = 0; i < n; i++) {
            uint32_t u = (uint32_t)(base + i);
            memcpy(&xs[i], &u, 4);
        }
        /* Sigmoid > 0.8f */
        opt_llvm_sigf_gt08(xs, o_opt, n);
        stock_llvm_sigf_gt08(xs, o_ref, n);
        libmvec_sigf_gt08(xs, o_mv, n);
        for (size_t i = 0; i < n; i++) {
            if (o_opt[i] != o_ref[i]) {
                a->diff_sig_glibc++;
                float e = (float)expl((long double)(-xs[i]));
                uint8_t cr = (uint8_t)((1.0f / (1.0f + e)) > 0.8f);
                if (o_opt[i] != cr) a->err_sig_cr++;
            }
            if (o_opt[i] != o_mv[i]) a->diff_sig_mvec++;
        }
        /* tanhf > 0.5f */
        opt_llvm_tanhf_gt05(xs, o_opt, n);
        stock_llvm_tanhf_gt05(xs, o_ref, n);
        libmvec_tanhf_gt05(xs, o_mv, n);
        for (size_t i = 0; i < n; i++) {
            if (o_opt[i] != o_ref[i]) {
                a->diff_tanh_glibc++;
                uint8_t cr = (uint8_t)(((float)tanhl((long double)xs[i])) > 0.5f);
                if (o_opt[i] != cr) a->err_tanh_cr++;
            }
            if (o_opt[i] != o_mv[i]) a->diff_tanh_mvec++;
        }
        /* erff > 0.5f */
        opt_llvm_erff_gt05(xs, o_opt, n);
        stock_llvm_erff_gt05(xs, o_ref, n);
        libmvec_erff_gt05(xs, o_mv, n);
        for (size_t i = 0; i < n; i++) {
            if (o_opt[i] != o_ref[i]) {
                a->diff_erf_glibc++;
                uint8_t cr = (uint8_t)(((float)erfl((long double)xs[i])) > 0.5f);
                if (o_opt[i] != cr) a->err_erf_cr++;
            }
            if (o_opt[i] != o_mv[i]) a->diff_erf_mvec++;
        }
    }
    return NULL;
}

static void run_exhaustive_f32(void) {
    enum { NT = 16 };
    pthread_t th[NT];
    SweepArg args[NT];
    uint64_t step = (1ULL << 32) / NT;
    uint64_t t0 = ns();
    for (int i = 0; i < NT; i++) {
        memset(&args[i], 0, sizeof(args[i]));
        args[i].lo = (uint64_t)i * step;
        args[i].hi = (uint64_t)(i + 1) * step;
        pthread_create(&th[i], NULL, sweep_worker, &args[i]);
    }
    SweepArg tot = {0};
    for (int i = 0; i < NT; i++) {
        pthread_join(th[i], NULL);
        tot.err_sig_cr += args[i].err_sig_cr;
        tot.err_tanh_cr += args[i].err_tanh_cr;
        tot.err_erf_cr += args[i].err_erf_cr;
        tot.diff_sig_glibc += args[i].diff_sig_glibc;
        tot.diff_tanh_glibc += args[i].diff_tanh_glibc;
        tot.diff_erf_glibc += args[i].diff_erf_glibc;
        tot.diff_sig_mvec += args[i].diff_sig_mvec;
        tot.diff_tanh_mvec += args[i].diff_tanh_mvec;
        tot.diff_erf_mvec += args[i].diff_erf_mvec;
    }
    double sec = (double)(ns() - t0) * 1e-9;
    printf("[ALL 2^32 binary32 exhaustive sweep in %.2fs (16 threads)]\n", sec);
    printf("  sigmoid(x)>0.8f : cr_errs=%llu  glibc_diffs=%llu  libmvec_diffs=%llu\n",
           (unsigned long long)tot.err_sig_cr,
           (unsigned long long)tot.diff_sig_glibc,
           (unsigned long long)tot.diff_sig_mvec);
    printf("  tanhf(x)  >0.5f : cr_errs=%llu  glibc_diffs=%llu  libmvec_diffs=%llu\n",
           (unsigned long long)tot.err_tanh_cr,
           (unsigned long long)tot.diff_tanh_glibc,
           (unsigned long long)tot.diff_tanh_mvec);
    printf("  erff(x)   >0.5f : cr_errs=%llu  glibc_diffs=%llu  libmvec_diffs=%llu\n",
           (unsigned long long)tot.err_erf_cr,
           (unsigned long long)tot.diff_erf_glibc,
           (unsigned long long)tot.diff_erf_mvec);
    if (tot.err_sig_cr || tot.err_tanh_cr || tot.err_erf_cr) {
        fprintf(stderr, "FATAL: CR error in exhaustive sweep!\n");
        exit(1);
    }
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_double);
    return (n & 1) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

typedef void (*FnF32)(const float *, uint8_t *, size_t);
typedef void (*FnF64)(const double *, uint8_t *, size_t);

static void bench_f32(const char *name, FnF32 f_stock, FnF32 f_mvec, FnF32 f_opt,
                      const float *x, size_t n, size_t reps) {
    uint8_t *o0 = aligned_alloc(64, n);
    uint8_t *o1 = aligned_alloc(64, n);
    uint8_t *o2 = aligned_alloc(64, n);
    f_stock(x, o0, n);
    f_mvec(x, o1, n);
    f_opt(x, o2, n);
    if (memcmp(o0, o2, n) != 0) {
        fprintf(stderr, "MISMATCH in %s bench!\n", name);
        exit(1);
    }
    enum { BLOCKS = 40 };
    double t_stock[BLOCKS], t_mvec[BLOCKS], t_opt[BLOCKS];
    for (int b = 0; b < BLOCKS; b++) {
        int order = b % 3;
        for (int k = 0; k < 3; k++) {
            int which = (order + k) % 3;
            uint64_t t0 = ns();
            if (which == 0) {
                for (size_t r = 0; r < reps; r++) { f_stock(x, o0, n); __asm__ volatile("" : : "r"(o0) : "memory"); }
                t_stock[b] = (double)(ns() - t0) / (double)(n * reps);
            } else if (which == 1) {
                for (size_t r = 0; r < reps * 4; r++) { f_mvec(x, o1, n); __asm__ volatile("" : : "r"(o1) : "memory"); }
                t_mvec[b] = (double)(ns() - t0) / (double)(n * reps * 4);
            } else {
                for (size_t r = 0; r < reps * 64; r++) { f_opt(x, o2, n); __asm__ volatile("" : : "r"(o2) : "memory"); }
                t_opt[b] = (double)(ns() - t0) / (double)(n * reps * 64);
            }
        }
    }
    double ms = median(t_stock, BLOCKS);
    double mm = median(t_mvec, BLOCKS);
    double mo = median(t_opt, BLOCKS);
    printf("  %-18s N=%-6zu | stock=%6.3f ns | libmvec=%6.4f ns | as-if=%6.4f ns | vs stock=%6.1fx | vs libmvec=%5.1fx\n",
           name, n, ms, mm, mo, ms / mo, mm / mo);
    free(o0); free(o1); free(o2);
}

static void bench_f64(const char *name, FnF64 f_stock, FnF64 f_mvec, FnF64 f_opt,
                      const double *x, size_t n, size_t reps) {
    uint8_t *o0 = aligned_alloc(64, n);
    uint8_t *o1 = aligned_alloc(64, n);
    uint8_t *o2 = aligned_alloc(64, n);
    f_stock(x, o0, n);
    f_mvec(x, o1, n);
    f_opt(x, o2, n);
    if (memcmp(o0, o2, n) != 0) {
        fprintf(stderr, "MISMATCH in %s bench!\n", name);
        exit(1);
    }
    enum { BLOCKS = 40 };
    double t_stock[BLOCKS], t_mvec[BLOCKS], t_opt[BLOCKS];
    for (int b = 0; b < BLOCKS; b++) {
        int order = b % 3;
        for (int k = 0; k < 3; k++) {
            int which = (order + k) % 3;
            uint64_t t0 = ns();
            if (which == 0) {
                for (size_t r = 0; r < reps; r++) { f_stock(x, o0, n); __asm__ volatile("" : : "r"(o0) : "memory"); }
                t_stock[b] = (double)(ns() - t0) / (double)(n * reps);
            } else if (which == 1) {
                for (size_t r = 0; r < reps * 4; r++) { f_mvec(x, o1, n); __asm__ volatile("" : : "r"(o1) : "memory"); }
                t_mvec[b] = (double)(ns() - t0) / (double)(n * reps * 4);
            } else {
                for (size_t r = 0; r < reps * 64; r++) { f_opt(x, o2, n); __asm__ volatile("" : : "r"(o2) : "memory"); }
                t_opt[b] = (double)(ns() - t0) / (double)(n * reps * 64);
            }
        }
    }
    double ms = median(t_stock, BLOCKS);
    double mm = median(t_mvec, BLOCKS);
    double mo = median(t_opt, BLOCKS);
    printf("  %-18s N=%-6zu | stock=%6.3f ns | libmvec=%6.4f ns | as-if=%6.4f ns | vs stock=%6.1fx | vs libmvec=%5.1fx\n",
           name, n, ms, mm, mo, ms / mo, mm / mo);
    free(o0); free(o1); free(o2);
}

int main(void) {
    run_exhaustive_f32();

    /* Pin to CPU 11 for quiet Zen 5 paired-block timing */
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(11, &set);
    (void)sched_setaffinity(0, sizeof(set), &set);

    size_t sizes[2] = {4096, 65536};
    printf("\n[Zen 5 CPU 11 paired-block benchmarks (40 rotating blocks, bit-exact verified)]\n");
    for (int si = 0; si < 2; si++) {
        size_t n = sizes[si];
        size_t reps = (n == 4096) ? 64 : 8;
        float *xf = aligned_alloc(64, n * sizeof(float));
        double *xd = aligned_alloc(64, n * sizeof(double));
        uint64_t s = 0x243f6a8885a308d3ULL ^ (uint64_t)n;
        for (size_t i = 0; i < n; i++) {
            double v = u01(&s) * 8.0 - 4.0;
            xf[i] = (float)v;
            xd[i] = v;
        }
        bench_f32("sigmoidf > 0.8f", stock_llvm_sigf_gt08, libmvec_sigf_gt08, opt_llvm_sigf_gt08, xf, n, reps);
        bench_f32("tanhf    > 0.5f", stock_llvm_tanhf_gt05, libmvec_tanhf_gt05, opt_llvm_tanhf_gt05, xf, n, reps);
        bench_f32("erff     > 0.5f", stock_llvm_erff_gt05, libmvec_erff_gt05, opt_llvm_erff_gt05, xf, n, reps);
        bench_f64("sigmoid  > 0.8",  stock_llvm_sig_gt08, libmvec_sig_gt08, opt_llvm_sig_gt08, xd, n, reps);
        bench_f64("tanh     > 0.5",  stock_llvm_tanh_gt05, libmvec_tanh_gt05, opt_llvm_tanh_gt05, xd, n, reps);
        bench_f64("erf      > 0.5",  stock_llvm_erf_gt05, libmvec_erf_gt05, opt_llvm_erf_gt05, xd, n, reps);
        free(xf); free(xd);
    }
    return 0;
}
