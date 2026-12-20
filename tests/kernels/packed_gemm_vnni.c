/*
 * Live Hardware Verification & Benchmark for the Raw-ELF Decoded
 * 2-Row x 2-Token AVX-512 VNNI Register-Tiled GEMM Microkernel (`as-if`).
 *
 * Linked directly against build/packed_gemm_vnni-x86_64.o (118 B, live-pinned
 * to AsIf.X86.PackedGemmVNNI.bytes by tools/check_text.py) and
 * build/quantdot_vnni-x86_64.o (47 B, live-pinned to AsIf.X86.QuantDot.bytes):
 *   1. Verifies 0 / 64 lane differences vs 4 independent calls to
 *      as_if_vnni_dot64_loop across n ∈ {0, 1, 2, 7, 16, 64, 128}
 *   2. Verifies B=2 batch invariance under adversarial x1 perturbation (0 diffs)
 *   3. Runs paired-block Zen 5 timing comparing 2x2 register-tiled VNNI vs
 *      4x independent B=1 VNNI dots (K = 4096 = 64 chunks, 256 rows)
 */

#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void as_if_vnni_dot64_loop(
    const uint8_t *wu, const int8_t *qx, int32_t *out16, uint64_t n);

extern void as_if_vnni_gemm_2x2_loop(
    const uint8_t *w0, const uint8_t *w1,
    const int8_t *x0, const int8_t *x1,
    int32_t *out64, uint64_t n);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7FEB352Du;
    x ^= x >> 15; x *= 0x846CA68Bu;
    x ^= x >> 16; return x;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0 &&
        strcmp(argv[2], "as_if_vnni_gemm_2x2_loop") == 0) {
        fwrite((const void *)(uintptr_t)&as_if_vnni_gemm_2x2_loop, 1, 118, stdout);
        return 0;
    }
    const uint64_t ns_list[7] = {0, 1, 2, 7, 16, 64, 128};
    const size_t max_bytes = 128 * 64;
    uint8_t *w0 = (uint8_t *)aligned_alloc(64, max_bytes);
    uint8_t *w1 = (uint8_t *)aligned_alloc(64, max_bytes);
    int8_t  *x0 = (int8_t  *)aligned_alloc(64, max_bytes);
    int8_t  *x1 = (int8_t  *)aligned_alloc(64, max_bytes);
    int8_t  *x1_adv = (int8_t *)aligned_alloc(64, max_bytes);

    for (size_t i = 0; i < max_bytes; ++i) {
        w0[i] = (uint8_t)(hash32((uint32_t)(i * 31u + 1u)) & 0x0Fu);
        w1[i] = (uint8_t)(hash32((uint32_t)(i * 37u + 2u)) & 0x0Fu);
        x0[i] = (int8_t)((int)(hash32((uint32_t)(i * 41u + 3u)) & 0xFFu) - 128);
        x1[i] = (int8_t)((int)(hash32((uint32_t)(i * 43u + 4u)) & 0xFFu) - 128);
        x1_adv[i] = (int8_t)((i & 1u) ? 127 : -128);
    }

    int32_t tiled[64], tiled_adv[64], ref[64];
    int total_diffs = 0, adv_diffs = 0;
    for (int t = 0; t < 7; ++t) {
        uint64_t n = ns_list[t];
        memset(tiled, 0x55, sizeof(tiled));
        memset(tiled_adv, 0x55, sizeof(tiled_adv));
        memset(ref, 0xAA, sizeof(ref));

        as_if_vnni_gemm_2x2_loop(w0, w1, x0, x1, tiled, n);
        as_if_vnni_gemm_2x2_loop(w0, w1, x0, x1_adv, tiled_adv, n);

        as_if_vnni_dot64_loop(w0, x0, ref + 0,  n);
        as_if_vnni_dot64_loop(w0, x1, ref + 16, n);
        as_if_vnni_dot64_loop(w1, x0, ref + 32, n);
        as_if_vnni_dot64_loop(w1, x1, ref + 48, n);

        for (int k = 0; k < 64; ++k) {
            if (tiled[k] != ref[k]) ++total_diffs;
        }
        /* Token 0 outputs (c00 = [0..15], c10 = [32..47]) must be 100% invariant to x1! */
        for (int k = 0; k < 16; ++k) {
            if (tiled[k] != tiled_adv[k]) ++adv_diffs;
            if (tiled[32 + k] != tiled_adv[32 + k]) ++adv_diffs;
        }
    }

    /* Paired-block throughput benchmark on Zen 5: M=512 rows, B=2 tokens, K=4096 (n=64 chunks) */
    const int M = 512;
    const uint64_t n_chunks = 64;
    const size_t row_bytes = (size_t)n_chunks * 64;
    uint8_t *W = (uint8_t *)aligned_alloc(64, (size_t)M * row_bytes);
    for (size_t i = 0; i < (size_t)M * row_bytes; ++i) {
        W[i] = (uint8_t)(hash32((uint32_t)(i * 19u + 7u)) & 0x0Fu);
    }

    enum { TRIALS = 21 };
    double t_tiled[TRIALS], t_iso[TRIALS];
    volatile int64_t sink = 0;
    for (int tr = 0; tr < TRIALS; ++tr) {
        uint64_t t0 = now_ns();
        for (int r = 0; r < M; r += 2) {
            as_if_vnni_gemm_2x2_loop(
                W + (size_t)r * row_bytes,
                W + (size_t)(r + 1) * row_bytes,
                x0, x1, tiled, n_chunks);
            sink += tiled[0] + tiled[16] + tiled[32] + tiled[48];
        }
        uint64_t t1 = now_ns();
        for (int r = 0; r < M; r += 2) {
            as_if_vnni_dot64_loop(W + (size_t)r * row_bytes,       x0, ref + 0,  n_chunks);
            as_if_vnni_dot64_loop(W + (size_t)r * row_bytes,       x1, ref + 16, n_chunks);
            as_if_vnni_dot64_loop(W + (size_t)(r + 1) * row_bytes, x0, ref + 32, n_chunks);
            as_if_vnni_dot64_loop(W + (size_t)(r + 1) * row_bytes, x1, ref + 48, n_chunks);
            sink += ref[0] + ref[16] + ref[32] + ref[48];
        }
        uint64_t t2 = now_ns();
        t_tiled[tr] = (double)(t1 - t0) * 1e-3;
        t_iso[tr]   = (double)(t2 - t1) * 1e-3;
    }
    qsort(t_tiled, TRIALS, sizeof(double), cmp_double);
    qsort(t_iso,   TRIALS, sizeof(double), cmp_double);
    double med_tiled = t_tiled[TRIALS / 2];
    double med_iso   = t_iso[TRIALS / 2];
    double gmacs_tiled = ((double)M * 2.0 * (double)(n_chunks * 64)) / (med_tiled * 1e3);

    printf("packed-gemm-vnni (raw-ELF 118 B): vs_4x_dot64_diffs=%d | adv_x1_batch_diffs=%d\n",
           total_diffs, adv_diffs);
    printf("  M=%d B=2 K=%llu (1T Zen 5): 2x2_tiled=%.2f us (%.1f GMAC/s) vs 4x_isolated=%.2f us -> %.2fx speedup (sink=%lld)\n",
           M, (unsigned long long)(n_chunks * 64), med_tiled, gmacs_tiled, med_iso,
           med_iso / med_tiled, (long long)sink);

    free(w0); free(w1); free(x0); free(x1); free(x1_adv); free(W);
    return (total_diffs == 0 && adv_diffs == 0) ? 0 : 1;
}
