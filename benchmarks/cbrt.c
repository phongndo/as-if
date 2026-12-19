#define _GNU_SOURCE
/* Input generators, kernels, and timing harness for the cbrt study. */
#include "clock.h"
#include "../kernels/x86_64/cbrt.h"
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern void stock_llvm_cbrtf_lt_2(const float *, uint8_t *, size_t);
extern void opt_llvm_cbrtf_lt_2(const float *, uint8_t *, size_t);
extern void stock_llvm_cbrtf_lt_neg1p5(const float *, uint8_t *, size_t);
extern void opt_llvm_cbrtf_lt_neg1p5(const float *, uint8_t *, size_t);
extern void stock_llvm_cbrt_lt_3(const double *, uint8_t *, size_t);
extern void opt_llvm_cbrt_lt_3(const double *, uint8_t *, size_t);

extern __m512 _ZGVeN16v_cbrtf(__m512);
extern __m512d _ZGVeN8v_cbrt(__m512d);

#ifdef HAVE_COREMATH
extern float cr_cbrtf(float);
extern double cr_cbrt(double);
#endif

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

void cbrt_inputs32(float *x, size_t n, uint32_t seed) {
    uint64_t s = 0x243f6a8885a308d3ULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    for (size_t i = 0; i < n; i++) {
        double v = (u01(&s) * 24.0 - 12.0);
        if ((i & 7) == 0) v *= 1e-6;
        else if ((i & 7) == 1) v *= 1e6;
        x[i] = (float)v;
    }
}

void cbrt_inputs64(double *x, size_t n, uint32_t seed) {
    uint64_t s = 0x517cc1b727220a95ULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    for (size_t i = 0; i < n; i++) {
        double v = (u01(&s) * 60.0 - 20.0);
        if ((i & 7) == 0) v *= 1e-12;
        else if ((i & 7) == 1) v *= 1e12;
        x[i] = v;
    }
}

static void glibc_cbrtf_impl(const float *x, float *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = cbrtf(x[i]);
}

static void coremath_cbrtf_impl(const float *x, float *out, size_t n) {
#ifdef HAVE_COREMATH
    for (size_t i = 0; i < n; i++) out[i] = cr_cbrtf(x[i]);
#else
    for (size_t i = 0; i < n; i++) out[i] = as_if_cbrtf_scalar(x[i]);
#endif
}

static void asif_cbrtf_impl(const float *x, float *out, size_t n) {
    as_if_cbrtf_row(x, out, n);
}

static void libmvec_cbrtf_impl(const float *x, float *out, size_t n) {
    size_t i = 0;
    for (; i + 16 <= n; i += 16)
        _mm512_storeu_ps(out + i, _ZGVeN16v_cbrtf(_mm512_loadu_ps(x + i)));
    for (; i < n; i++) out[i] = cbrtf(x[i]);
}

uint64_t measure_cbrtf_cr(int kind, const float *x, float *out, size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, float *, size_t) =
        (kind == 0) ? glibc_cbrtf_impl
                    : (kind == 1 ? asif_cbrtf_impl
                                 : (kind == 2 ? libmvec_cbrtf_impl : coremath_cbrtf_impl));
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_cbrtf_llvm(int kind, int which, const float *x, uint8_t *out,
                            size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, uint8_t *, size_t) =
        (which == 0) ? (kind == 0 ? stock_llvm_cbrtf_lt_2 : opt_llvm_cbrtf_lt_2)
                     : (kind == 0 ? stock_llvm_cbrtf_lt_neg1p5 : opt_llvm_cbrtf_lt_neg1p5);
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_cbrt_f64_llvm(int kind, const double *x, uint8_t *out,
                               size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const double *, uint8_t *, size_t) =
        (kind == 0) ? stock_llvm_cbrt_lt_3 : opt_llvm_cbrt_lt_3;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

int cbrt_have_coremath(void) {
#ifdef HAVE_COREMATH
    return 1;
#else
    return 0;
#endif
}

size_t count_libmvec_cbrtf_errors(const float *x, size_t n) {
    float *mv = malloc(n * sizeof(float));
    float *ref = malloc(n * sizeof(float));
    libmvec_cbrtf_impl(x, mv, n);
    coremath_cbrtf_impl(x, ref, n);
    size_t errs = 0;
    for (size_t i = 0; i < n; i++)
        if (as_if_cbrt_f32_to_u32(mv[i]) != as_if_cbrt_f32_to_u32(ref[i]))
            errs++;
    free(mv);
    free(ref);
    return errs;
}

size_t count_glibc_cbrt_f64_errors(const double *x, size_t n) {
    size_t errs = 0;
#ifdef HAVE_COREMATH
    for (size_t i = 0; i < n; i++) {
        uint64_t a, b;
        double g = cbrt(x[i]), r = cr_cbrt(x[i]);
        memcpy(&a, &g, 8);
        memcpy(&b, &r, 8);
        if (a != b) errs++;
    }
#else
    (void)x; (void)n;
#endif
    return errs;
}
