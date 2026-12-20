#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for the raw-binary ARM64 NEON LayerNorm
 * Pass-1 Sum (32 B) & Pass-2 Centered Variance (40 B) kernels
 * (`kernels/aarch64/layernorm_neon.S`), proved in `AsIf/AArch64/LayerNormNEON.lean`
 * to match x86-64 AVX-512F (`AsIf.X86.LayerNorm`) and RISC-V RVV 1.0
 * (`AsIf.RISCV.LayerNormRVV`) bit-for-bit across all finite binary32 inputs.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_layernorm_sum_neon_loop(float acc[4], const float *x, size_t n_blocks);
extern void as_if_layernorm_var_neon_loop(float acc[4], const float *x, size_t n_blocks, float mu);

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_SUM_32B[32] = {
    0xe2, 0x00, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x04, 0xc1, 0x3c, 0x00, 0xd4, 0x21, 0x4e,
    0x42, 0x04, 0x00, 0xf1, 0xa1, 0xff, 0xff, 0x54,
    0x00, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6
};

static const uint8_t PROVED_VAR_40B[40] = {
    0x22, 0x01, 0x00, 0xb4, 0x03, 0x04, 0x04, 0x4e,
    0x00, 0x00, 0xc0, 0x3d, 0x21, 0x04, 0xc1, 0x3c,
    0x21, 0xd4, 0xa3, 0x4e, 0x20, 0xcc, 0x21, 0x4e,
    0x42, 0x04, 0x00, 0xf1, 0x81, 0xff, 0xff, 0x54,
    0x00, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6
};

static void scalar_sum4(float acc[4], const float *x, size_t n_blocks) {
    for (size_t k = 0; k < n_blocks; k++) {
        for (int i = 0; i < 4; i++) acc[i] = acc[i] + x[4 * k + (size_t)i];
    }
}

static void scalar_var4(float acc[4], const float *x, size_t n_blocks, float mu) {
    for (size_t k = 0; k < n_blocks; k++) {
        for (int i = 0; i < 4; i++) {
            float d = x[4 * k + (size_t)i] - mu;
            acc[i] = fmaf(d, d, acc[i]);
        }
    }
}

int main(void) {
    const uint8_t *m_sum = (const uint8_t *)(uintptr_t)&as_if_layernorm_sum_neon_loop;
    const uint8_t *m_var = (const uint8_t *)(uintptr_t)&as_if_layernorm_var_neon_loop;
    int sum_byte_diffs = 0, var_byte_diffs = 0;
    for (int i = 0; i < 32; i++) if (m_sum[i] != PROVED_SUM_32B[i]) sum_byte_diffs++;
    for (int i = 0; i < 40; i++) if (m_var[i] != PROVED_VAR_40B[i]) var_byte_diffs++;

    const size_t ns[6] = { 0, 1, 2, 7, 32, 256 };
    float x[1024];
    uint32_t rng = 0x13579BDFu;
    for (int i = 0; i < 1024; i++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        x[i] = 1000.0f + ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
    }

    int sum_bit_diffs = 0, var_bit_diffs = 0;
    uint64_t h_sum = 14695981039346656037ULL;
    uint64_t h_var = 14695981039346656037ULL;
    for (int t = 0; t < 6; t++) {
        float acc_g[4] = { 0.25f, -0.5f, 1.0f, -2.0f };
        float acc_r[4] = { 0.25f, -0.5f, 1.0f, -2.0f };
        as_if_layernorm_sum_neon_loop(acc_g, x, ns[t]);
        scalar_sum4(acc_r, x, ns[t]);
        for (int i = 0; i < 4; i++) {
            if (f2u(acc_g[i]) != f2u(acc_r[i])) sum_bit_diffs++;
            h_sum ^= (uint64_t)f2u(acc_g[i]); h_sum *= 1099511628211ULL;
        }
        float mu = 1000.0125f;
        float vacc_g[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
        float vacc_r[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
        as_if_layernorm_var_neon_loop(vacc_g, x, ns[t], mu);
        scalar_var4(vacc_r, x, ns[t], mu);
        for (int i = 0; i < 4; i++) {
            if (f2u(vacc_g[i]) != f2u(vacc_r[i])) var_bit_diffs++;
            h_var ^= (uint64_t)f2u(vacc_g[i]); h_var *= 1099511628211ULL;
        }
    }

    enum { N_B = 65536, REPS = 400 };
    float *bx = (float *)malloc(N_B * sizeof(float));
    for (int i = 0; i < N_B; i++) bx[i] = x[i & 1023];
    float acc[4] = {0, 0, 0, 0};
    volatile float sink = 0.0f;

    uint64_t t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
        acc[0] = acc[1] = acc[2] = acc[3] = 0.0f;
        as_if_layernorm_sum_neon_loop(acc, bx, N_B / 4);
        sink += acc[0];
    }
    double ns_sum = (double)(now_ns() - t0) / ((double)N_B * REPS);

    t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
        acc[0] = acc[1] = acc[2] = acc[3] = 0.0f;
        as_if_layernorm_var_neon_loop(acc, bx, N_B / 4, 1000.0125f);
        sink += acc[0];
    }
    double ns_var = (double)(now_ns() - t0) / ((double)N_B * REPS);
    free(bx);

    printf("layernorm-neon (raw-binary ARM64 NEON 32B sum + 40B var): "
           "mapped_diffs=(%d/32, %d/40)  bit_diffs=(%d/24, %d/24)  "
           "hash_sum=%016llx  hash_var=%016llx\n",
           sum_byte_diffs, var_byte_diffs, sum_bit_diffs, var_bit_diffs,
           (unsigned long long)h_sum, (unsigned long long)h_var);
    printf("  bench(N=65536): sum=%.4f ns/el  var=%.4f ns/el [sink=%.2f]\n",
           ns_sum, ns_var, (double)sink);
    return (sum_byte_diffs == 0 && var_byte_diffs == 0 &&
            sum_bit_diffs == 0 && var_bit_diffs == 0) ? 0 : 1;
}
