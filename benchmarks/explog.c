#define _GNU_SOURCE
/* Input generators, AVX-512 libmvec baselines, and timing harness for the explog study. */
#include "clock.h"
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern void stock_llvm_expf_gt05(const float *, uint8_t *, size_t);
extern void opt_llvm_expf_gt05(const float *, uint8_t *, size_t);
extern void stock_llvm_logf_gtneg1(const float *, uint8_t *, size_t);
extern void opt_llvm_logf_gtneg1(const float *, uint8_t *, size_t);
extern void stock_llvm_exp_gt05(const double *, uint8_t *, size_t);
extern void opt_llvm_exp_gt05(const double *, uint8_t *, size_t);
extern void stock_llvm_log_gtneg1(const double *, uint8_t *, size_t);
extern void opt_llvm_log_gtneg1(const double *, uint8_t *, size_t);

extern __m512 _ZGVeN16v_expf(__m512);
extern __m512 _ZGVeN16v_logf(__m512);
extern __m512d _ZGVeN8v_exp(__m512d);
extern __m512d _ZGVeN8v_log(__m512d);

static inline uint64_t splitmix64(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline double u01(uint64_t *s) {
    return (double)(splitmix64(s) >> 11) * (1.0 / (double)(1ULL << 53));
}

static inline void check_mxcsr(void) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) abort();
}

/* mode 0: exp inputs in [-4, 4]; mode 1: log inputs in [-0.25, 2.25] (incl. negative NaN domain!) */
void explog_inputs32(float *x, size_t n, uint32_t seed, int mode) {
    uint64_t s = (mode ? 0x6a09e667f3bcc908ULL : 0xbb67ae8584caa73bULL) ^
                 ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    for (size_t i = 0; i < n; i++) {
        double u = u01(&s);
        x[i] = (float)(mode ? (u * 2.5 - 0.25) : (u * 8.0 - 4.0));
    }
}

void explog_inputs64(double *x, size_t n, uint32_t seed, int mode) {
    uint64_t s = (mode ? 0x3c6ef372fe94f82bULL : 0xa54ff53a5f1d36f1ULL) ^
                 ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    for (size_t i = 0; i < n; i++) {
        double u = u01(&s);
        x[i] = mode ? (u * 2.5 - 0.25) : (u * 8.0 - 4.0);
    }
}

static void libmvec_expf_gt05(const float *x, uint8_t *out, size_t n) {
    __m512 thr = _mm512_set1_ps(0.5f);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512 v = _ZGVeN16v_expf(_mm512_loadu_ps(x + i));
        __mmask16 m = _mm512_cmp_ps_mask(v, thr, _CMP_GT_OQ);
        _mm_storeu_si128((__m128i *)(out + i), _mm_maskz_set1_epi8(m, 1));
    }
    for (; i < n; i++) out[i] = (uint8_t)(expf(x[i]) > 0.5f);
}

static void libmvec_logf_gtneg1(const float *x, uint8_t *out, size_t n) {
    __m512 thr = _mm512_set1_ps(-1.0f);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512 v = _ZGVeN16v_logf(_mm512_loadu_ps(x + i));
        __mmask16 m = _mm512_cmp_ps_mask(v, thr, _CMP_GT_OQ);
        _mm_storeu_si128((__m128i *)(out + i), _mm_maskz_set1_epi8(m, 1));
    }
    for (; i < n; i++) out[i] = (uint8_t)(logf(x[i]) > -1.0f);
}

static void libmvec_exp_gt05(const double *x, uint8_t *out, size_t n) {
    __m512d thr = _mm512_set1_pd(0.5);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512d v = _ZGVeN8v_exp(_mm512_loadu_pd(x + i));
        __mmask8 m = _mm512_cmp_pd_mask(v, thr, _CMP_GT_OQ);
        uint64_t b = (uint64_t)_mm_cvtsi128_si64(_mm_maskz_set1_epi8((__mmask16)m, 1));
        memcpy(out + i, &b, 8);
    }
    for (; i < n; i++) out[i] = (uint8_t)(exp(x[i]) > 0.5);
}

static void libmvec_log_gtneg1(const double *x, uint8_t *out, size_t n) {
    __m512d thr = _mm512_set1_pd(-1.0);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512d v = _ZGVeN8v_log(_mm512_loadu_pd(x + i));
        __mmask8 m = _mm512_cmp_pd_mask(v, thr, _CMP_GT_OQ);
        uint64_t b = (uint64_t)_mm_cvtsi128_si64(_mm_maskz_set1_epi8((__mmask16)m, 1));
        memcpy(out + i, &b, 8);
    }
    for (; i < n; i++) out[i] = (uint8_t)(log(x[i]) > -1.0);
}

/* impl: 0=stock, 1=asif_llvm, 2=libmvec; which: 0=expf, 1=logf */
uint64_t measure_explog_f32(int impl, int which, const float *x, uint8_t *out, size_t n, size_t reps) {
    check_mxcsr();
    uint64_t t0 = ns();
    for (size_t r = 0; r < reps; r++) {
        if (which == 0) {
            if (impl == 0) stock_llvm_expf_gt05(x, out, n);
            else if (impl == 1) opt_llvm_expf_gt05(x, out, n);
            else libmvec_expf_gt05(x, out, n);
        } else {
            if (impl == 0) stock_llvm_logf_gtneg1(x, out, n);
            else if (impl == 1) opt_llvm_logf_gtneg1(x, out, n);
            else libmvec_logf_gtneg1(x, out, n);
        }
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

/* impl: 0=stock, 1=asif_llvm, 2=libmvec; which: 0=exp, 1=log */
uint64_t measure_explog_f64(int impl, int which, const double *x, uint8_t *out, size_t n, size_t reps) {
    check_mxcsr();
    uint64_t t0 = ns();
    for (size_t r = 0; r < reps; r++) {
        if (which == 0) {
            if (impl == 0) stock_llvm_exp_gt05(x, out, n);
            else if (impl == 1) opt_llvm_exp_gt05(x, out, n);
            else libmvec_exp_gt05(x, out, n);
        } else {
            if (impl == 0) stock_llvm_log_gtneg1(x, out, n);
            else if (impl == 1) opt_llvm_log_gtneg1(x, out, n);
            else libmvec_log_gtneg1(x, out, n);
        }
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}
