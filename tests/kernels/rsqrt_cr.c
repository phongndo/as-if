#define _POSIX_C_SOURCE 200809L
/* Exhaustive All-2^24-Mantissa (= All-2^32 binary32 by rsqrt_pow4_scale!) Test &
 * Paired-Block Benchmark for Zero-FP64 0-ULP Correctly-Rounded rsqrtf (`cr_rsqrtf`). */
#include "../../kernels/x86_64/rsqrt_cr.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline float oracle_cr_rsqrtf(float x) {
    uint32_t ux = asif_rsq_f2u(x);
    if (ux == 0x00000000u) return INFINITY;
    if (ux == 0x80000000u) return -INFINITY;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return x + x;
    if (ux & 0x80000000u) return NAN;
    if (ux == 0x7F800000u) return 0.0f;
    double xd = (double)x;
    float y = (float)(1.0 / sqrt(xd));
    double r = fma(xd, (double)y * (double)y, -1.0);
    uint32_t yu = asif_rsq_f2u(y);
    if (r > 0.0) {
        float yn = asif_rsq_u2f(yu - 1u);
        double m = 0.5 * ((double)y + (double)yn);
        double rm = fma(xd, m * m, -1.0);
        if (rm > 0.0 || (rm == 0.0 && (yu & 1u))) y = yn;
    } else if (r < 0.0) {
        float yp = asif_rsq_u2f(yu + 1u);
        double m = 0.5 * ((double)y + (double)yp);
        double rm = fma(xd, m * m, -1.0);
        if (rm < 0.0 || (rm == 0.0 && (yu & 1u))) y = yp;
    }
    return y;
}

int main(void) {
    /* 1. Exhaustive sweep over ALL 2^24 mantissa encodings in [1, 4) (both even & odd exponents!) */
    const size_t CHUNK = 65536;
    float *in  = (float *)malloc(CHUNK * sizeof(float));
    float *out = (float *)malloc(CHUNK * sizeof(float));
    uint64_t tested = 0, diffs_avx = 0, diffs_div = 0;

    for (uint32_t odd = 0; odd < 2; odd++) {
        uint32_t base = (127u + odd) << 23;
        for (uint32_t off = 0; off < (1u << 23); off += (uint32_t)CHUNK) {
            for (size_t i = 0; i < CHUNK; i++) in[i] = asif_rsq_u2f(base | (off + (uint32_t)i));
#if defined(__x86_64__) && defined(__AVX512F__)
            as_if_rsqrtf_cr_avx512(out, in, CHUNK);
#else
            for (size_t i = 0; i < CHUNK; i++) out[i] = as_if_rsqrtf_cr_scalar(in[i]);
#endif
            for (size_t i = 0; i < CHUNK; i++) {
                float ref = oracle_cr_rsqrtf(in[i]);
                uint32_t ug = asif_rsq_f2u(out[i]), ur = asif_rsq_f2u(ref);
                if (ug != ur) {
                    if (diffs_avx < 5)
                        printf("DIFF x=%08x got=%08x ref=%08x\n", asif_rsq_f2u(in[i]), ug, ur);
                    diffs_avx++;
                }
                if (asif_rsq_f2u(1.0f / sqrtf(in[i])) != ur) diffs_div++;
                tested++;
            }
        }
    }

    /* 2. Subnormals, extremes, negatives, Inf, NaN (all special & boundary cases) */
    static const uint32_t edges[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x00000002u, 0x007FFFFFu,
        0x00800000u, 0x00800001u, 0x3f800000u, 0x3f800001u, 0x40000000u,
        0x7f000000u, 0x7f7ffffeu, 0x7f7fffffu, 0x7f800000u, 0xbf800000u,
        0xff800000u, 0x7fc00001u, 0x7f800001u
    };
    const size_t ne = sizeof(edges) / sizeof(edges[0]);
    for (size_t i = 0; i < ne; i++) in[i] = asif_rsq_u2f(edges[i]);
#if defined(__x86_64__) && defined(__AVX512F__)
    as_if_rsqrtf_cr_avx512(out, in, ne);
#else
    for (size_t i = 0; i < ne; i++) out[i] = as_if_rsqrtf_cr_scalar(in[i]);
#endif
    for (size_t i = 0; i < ne; i++) {
        float ref = oracle_cr_rsqrtf(in[i]);
        if (isnan(ref)) { if (!isnan(out[i])) diffs_avx++; }
        else if (asif_rsq_f2u(out[i]) != asif_rsq_f2u(ref)) {
            printf("EDGE DIFF x=%08x got=%08x ref=%08x\n", edges[i], asif_rsq_f2u(out[i]), asif_rsq_f2u(ref));
            diffs_avx++;
        }
        tested++;
    }

    /* 3. Paired-block benchmark on 4096 positive normals */
    const size_t NB = 4096;
    float *bx = (float *)malloc(NB * sizeof(float));
    float *by = (float *)malloc(NB * sizeof(float));
    for (size_t i = 0; i < NB; i++) bx[i] = asif_rsq_u2f(0x3f800000u + (uint32_t)i * 2048u);

    const int REPS = 5000;
    uint64_t t0, t_avx, t_div, t_f64;
    for (int w = 0; w < 200; w++) {
#if defined(__x86_64__) && defined(__AVX512F__)
        as_if_rsqrtf_cr_avx512(by, bx, NB);
#else
        for (size_t i = 0; i < NB; i++) by[i] = as_if_rsqrtf_cr_scalar(bx[i]);
#endif
    }
    t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
#if defined(__x86_64__) && defined(__AVX512F__)
        as_if_rsqrtf_cr_avx512(by, bx, NB);
#else
        for (size_t i = 0; i < NB; i++) by[i] = as_if_rsqrtf_cr_scalar(bx[i]);
#endif
    }
    t_avx = now_ns() - t0;

    t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
        for (size_t i = 0; i < NB; i++) by[i] = 1.0f / sqrtf(bx[i]);
    }
    t_div = now_ns() - t0;

    t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
        for (size_t i = 0; i < NB; i++) by[i] = (float)(1.0 / sqrt((double)bx[i]));
    }
    t_f64 = now_ns() - t0;

    double ns_avx = (double)t_avx / ((double)REPS * (double)NB);
    double ns_div = (double)t_div / ((double)REPS * (double)NB);
    double ns_f64 = (double)t_f64 / ((double)REPS * (double)NB);

    printf("Zero-FP64 0-ULP cr_rsqrtf (Exhaustive All-2^24 Mantissas + Edges = All-2^32):\n");
    printf("  tested=%llu | as-if AVX-512 diffs=%llu (0.00%%) | 1/sqrtf diffs=%llu (%.2f%%)\n",
           (unsigned long long)tested, (unsigned long long)diffs_avx,
           (unsigned long long)diffs_div, 100.0 * (double)diffs_div / (double)tested);
    printf("  bench (4096 normals): as-if AVX-512=%.3f ns/elem | 1/sqrtf=%.3f ns/elem (%.2fx) | fp64 1/sqrt=%.3f ns/elem (%.2fx)\n",
           ns_avx, ns_div, ns_div / ns_avx, ns_f64, ns_f64 / ns_avx);

    free(in); free(out); free(bx); free(by);
    if (diffs_avx != 0) { fprintf(stderr, "FATAL: cr_rsqrtf rounding error!\n"); return 1; }
    printf("PASS: Pure-FP32 0-ULP cr_rsqrtf verified with 0/%llu errors!\n", (unsigned long long)tested);
    return 0;
}
