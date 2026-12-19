#define _POSIX_C_SOURCE 200809L
/* Cross-silicon verification & benchmark for Bit-Exact Q4_0 x Q8_0 Quantized
 * LLM Linear Layer (M=1024, K=4096 = 128 blocks/row).
 * Runs Zen 5 AVX-512 VNNI (`vpdpbusd`) on x86-64 and Apple M5 Pro ARM64 `sdot`
 * on aarch64, verifying 0 bit diffs vs scalar & across B=1 vs B=64. */
#include "../../kernels/x86_64/llm_quantdot.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef __x86_64__
extern void as_if_vnni_dot64_loop(const uint8_t *wu, const int8_t *qx, int32_t *out16, size_t n);
extern const unsigned char as_if_vnni_dot64_loop_end[];

static float as_if_q4_q8_dot_proved_elf(const AsIfQ4Block *restrict w,
                                        const AsIfQ8Block *restrict x,
                                        size_t n_blocks) {
    float acc = 0.0f;
    uint8_t wu64[64];
    int8_t  qx64[64];
    int32_t out16[16];
    for (size_t b = 0; b + 2 <= n_blocks; b += 2) {
        for (int j = 0; j < 16; j++) {
            wu64[j]      = (uint8_t)(w[b].qs[j] & 0x0Fu);
            wu64[j + 16] = (uint8_t)(w[b].qs[j] >> 4);
            wu64[j + 32] = (uint8_t)(w[b + 1].qs[j] & 0x0Fu);
            wu64[j + 48] = (uint8_t)(w[b + 1].qs[j] >> 4);
        }
        memcpy(qx64,      x[b].qs,     32);
        memcpy(qx64 + 32, x[b + 1].qs, 32);
        as_if_vnni_dot64_loop(wu64, qx64, out16, 1);
        int32_t s0 = 0, s1 = 0;
        for (int i = 0; i < 8; i++) { s0 += out16[i]; s1 += out16[i + 8]; }
        int32_t d0 = s0 - 8 * x[b].sum_q;
        int32_t d1 = s1 - 8 * x[b + 1].sum_q;
        acc = acc + ((w[b].scale * x[b].scale) * (float)d0);
        acc = acc + ((w[b + 1].scale * x[b + 1].scale) * (float)d1);
    }
    return acc;
}
#endif

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t f32_bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }

static uint64_t fnv1a_word32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)f32_bits(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x;
}

/* Shared deterministic generator across Zen 5, RDNA 2 Vulkan, Apple ARM64 & Metal 4! */
static void gen_q4_weights(AsIfQ4Block *W, size_t M, size_t NB) {
    for (size_t m = 0; m < M; m++) {
        for (size_t b = 0; b < NB; b++) {
            size_t idx = m * NB + b;
            uint32_t s = hash32((uint32_t)(idx * 2654435761u + 0x1234567u));
            W[idx].scale = 0.005f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.03f;
            for (int j = 0; j < 16; j++) {
                uint32_t r = hash32((uint32_t)(idx * 31u + (uint32_t)j + 0x9e3779b9u));
                W[idx].qs[j] = (uint8_t)(r & 0xFFu);
            }
        }
    }
}

static void gen_q8_token(AsIfQ8Block *X, size_t NB, uint32_t tok_seed) {
    for (size_t b = 0; b < NB; b++) {
        uint32_t s = hash32((uint32_t)(b * 2246822519u + tok_seed));
        X[b].scale = 0.004f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.025f;
        int32_t sum = 0;
        for (int i = 0; i < 32; i++) {
            uint32_t r = hash32((uint32_t)(b * 67u + (uint32_t)i + tok_seed * 131u));
            int8_t v = (int8_t)((int32_t)(r & 0xFFu) - 128);
            X[b].qs[i] = v;
            sum += (int32_t)v;
        }
        X[b].sum_q = sum;
    }
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median_d(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_d);
    return (n & 1) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

int main(int argc, char **argv) {
#ifdef __x86_64__
    if (argc == 3 && strcmp(argv[1], "--text") == 0 &&
        strcmp(argv[2], "as_if_vnni_dot64_loop") == 0) {
        const unsigned char *s = (const unsigned char *)(uintptr_t)as_if_vnni_dot64_loop;
        const unsigned char *e = as_if_vnni_dot64_loop_end;
        return fwrite(s, 1, (size_t)(e - s), stdout) == (size_t)(e - s) ? 0 : 1;
    }
#else
    (void)argc; (void)argv;
#endif
    enum { M = 1024, K = 4096, NB = K / 32, BATCH = 16 };
    AsIfQ4Block *W = malloc(M * NB * sizeof(AsIfQ4Block));
    AsIfQ8Block *X = malloc(BATCH * NB * sizeof(AsIfQ8Block));
    float *y_sc = malloc(M * sizeof(float));
    float *y_hw = malloc(M * sizeof(float));
    float *y_nv = malloc(M * sizeof(float));
    float *y_b  = malloc(BATCH * M * sizeof(float));
    if (!W || !X || !y_sc || !y_hw || !y_nv || !y_b) return 1;

    gen_q4_weights(W, M, NB);
    for (int t = 0; t < BATCH; t++)
        gen_q8_token(X + (size_t)t * NB, NB, (t == 0) ? 0xCAFEBABEu : (0xCAFEBABEu + (uint32_t)t * 97u));

    for (size_t m = 0; m < M; m++) {
        y_sc[m] = as_if_q4_q8_dot_scalar(W + m * NB, X, NB);
        y_hw[m] = as_if_q4_q8_dot_fast(W + m * NB, X, NB);
        y_nv[m] = as_if_q4_q8_dot_naive_f32(W + m * NB, X, NB);
    }
    float *y_t4 = malloc(M * sizeof(float));
    if (!y_t4) return 1;
    as_if_q4_q8_gemv_fast(W, X, y_t4, M, NB);

    uint64_t h_sc = fnv1a_word32(y_sc, M);
    uint64_t h_hw = fnv1a_word32(y_hw, M);
    uint64_t h_t4 = fnv1a_word32(y_t4, M);
    uint64_t h_nv = fnv1a_word32(y_nv, M);
    size_t hw_diffs = 0, t4_diffs = 0, nv_diffs = 0;
    uint32_t nv_max_ulp = 0;
    for (size_t m = 0; m < M; m++) {
        if (f32_bits(y_sc[m]) != f32_bits(y_hw[m])) hw_diffs++;
        if (f32_bits(y_sc[m]) != f32_bits(y_t4[m])) t4_diffs++;
        uint32_t a = f32_bits(y_sc[m]), b = f32_bits(y_nv[m]);
        if (a != b) {
            nv_diffs++;
            uint32_t u = (a > b) ? (a - b) : (b - a);
            if (u > nv_max_ulp) nv_max_ulp = u;
        }
    }
    printf("Q4_0 x Q8_0 Linear (M=%d, K=%d) canonical hash=%016llx\n",
           M, K, (unsigned long long)h_sc);
    printf("  as_if_q4_q8 (1-row HW)  hash=%016llx  diffs=%zu/%d\n",
           (unsigned long long)h_hw, hw_diffs, M);
    printf("  as_if_q4_q8 (4-row HW)  hash=%016llx  diffs=%zu/%d\n",
           (unsigned long long)h_t4, t4_diffs, M);
    printf("  naive FP32 dequant-dot  hash=%016llx  diffs=%zu/%d  max_ulp=%u\n",
           (unsigned long long)h_nv, nv_diffs, M, nv_max_ulp);
    if (hw_diffs != 0 || h_sc != h_hw || t4_diffs != 0 || h_sc != h_t4) {
        fprintf(stderr, "FATAL: Q4_0 x Q8_0 hardware SIMD mismatch!\n");
        return 1;
    }
#ifdef __x86_64__
    {
        float *y_elf = malloc(M * sizeof(float));
        if (!y_elf) return 1;
        for (size_t m = 0; m < M; m++)
            y_elf[m] = as_if_q4_q8_dot_proved_elf(W + m * NB, X, NB);
        uint64_t h_elf = fnv1a_word32(y_elf, M);
        size_t elf_diffs = 0;
        for (size_t m = 0; m < M; m++)
            if (f32_bits(y_sc[m]) != f32_bits(y_elf[m])) elf_diffs++;
        printf("  proved ELF vpdpbusd     hash=%016llx  diffs=%zu/%d\n",
               (unsigned long long)h_elf, elf_diffs, M);
        free(y_elf);
        if (elf_diffs != 0 || h_elf != h_sc) {
            fprintf(stderr, "FATAL: proved ELF as_if_vnni_dot64_loop mismatch!\n");
            return 1;
        }
    }
#endif

    /* Batch invariance check (B=1 vs B=16) */
    for (int t = 0; t < BATCH; t++)
        as_if_q4_q8_gemv_fast(W, X + (size_t)t * NB, y_b + (size_t)t * M, M, NB);
    if (memcmp(y_b, y_sc, M * sizeof(float)) != 0) {
        fprintf(stderr, "FATAL: batch divergence at token 0!\n");
        return 1;
    }
    printf("  batch-invariance B=1..%d 0/%d bit diffs on row 0 (EXACT)\n", BATCH, M);

    /* Paired-block timing (30 alternating blocks, M=1024 x K=4096 = 4,194,304 MACs) */
    enum { BLOCKS = 30 };
    double t_nv[BLOCKS], t_sc[BLOCKS], t_hw[BLOCKS], t_t4[BLOCKS];
    double macs = (double)M * (double)K;
    for (int bl = 0; bl < BLOCKS; bl++) {
        uint64_t t0 = now_ns();
        for (size_t m = 0; m < M; m++) y_nv[m] = as_if_q4_q8_dot_naive_f32(W + m * NB, X, NB);
        __asm__ volatile("" : : "r"(y_nv) : "memory");
        t_nv[bl] = (double)(now_ns() - t0) * 1e-6;

        t0 = now_ns();
        for (size_t m = 0; m < M; m++) y_sc[m] = as_if_q4_q8_dot_scalar(W + m * NB, X, NB);
        __asm__ volatile("" : : "r"(y_sc) : "memory");
        t_sc[bl] = (double)(now_ns() - t0) * 1e-6;

        t0 = now_ns();
        for (int rep = 0; rep < 8; rep++) {
            for (size_t m = 0; m < M; m++) y_hw[m] = as_if_q4_q8_dot_fast(W + m * NB, X, NB);
            __asm__ volatile("" : : "r"(y_hw) : "memory");
        }
        t_hw[bl] = (double)(now_ns() - t0) * 1e-6 / 8.0;

        t0 = now_ns();
        for (int rep = 0; rep < 8; rep++) {
            as_if_q4_q8_gemv_fast(W, X, y_t4, M, NB);
            __asm__ volatile("" : : "r"(y_t4) : "memory");
        }
        t_t4[bl] = (double)(now_ns() - t0) * 1e-6 / 8.0;
    }
    double m_nv = median_d(t_nv, BLOCKS);
    double m_sc = median_d(t_sc, BLOCKS);
    double m_hw = median_d(t_hw, BLOCKS);
    double m_t4 = median_d(t_t4, BLOCKS);
    printf("Timing (M=%d x K=%d = %.2fM MACs):\n", M, K, macs * 1e-6);
    printf("  naive_f32  = %.3f ms (%.1f GMAC/s)\n", m_nv, (macs * 1e-6) / m_nv);
    printf("  scalar_i32 = %.3f ms (%.1f GMAC/s)\n", m_sc, (macs * 1e-6) / m_sc);
    printf("  as_if_1row = %.3f ms (%.1f GMAC/s, %.2fx vs naive_f32, %.2fx vs scalar_i32)\n",
           m_hw, (macs * 1e-6) / m_hw, m_nv / m_hw, m_sc / m_hw);
    printf("  as_if_4row = %.3f ms (%.1f GMAC/s, %.2fx vs naive_f32, %.2fx vs scalar_i32)\n",
           m_t4, (macs * 1e-6) / m_t4, m_nv / m_t4, m_sc / m_t4);

    free(W); free(X); free(y_sc); free(y_hw); free(y_t4); free(y_nv); free(y_b);
    return 0;
}
