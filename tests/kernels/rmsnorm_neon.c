#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for BOTH raw-binary ARM64 NEON RMSNorm
 * loops (`kernels/aarch64/rmsnorm_neon.S`):
 *   - Pass 1 Sum-of-Squares: `as_if_rmsnorm_sq_neon_loop` (32 B, SHA-256 6dc0f6a3...)
 *   - Pass 2 Scale:          `as_if_rmsnorm_scale_neon_loop` (40 B, SHA-256 0af247dd...)
 * Proved in `AsIf/AArch64/RMSNormNEON.lean` & `AsIf/RISCV/RMSNormRVV.lean` to match
 * x86-64 AVX-512F (`AsIf.X86.RMSNorm`) and RISC-V RVV 1.0 VLA bit-for-bit!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_rmsnorm_sq_neon_loop(float acc[4], const float *x, size_t n_blocks);
extern void as_if_rmsnorm_scale_neon_loop(float *out, const float *x, const float *w,
                                          size_t n_vec4, float inv_rms);

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_SQ_32B[32] = {
    0xe2, 0x00, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x04, 0xc1, 0x3c, 0x20, 0xcc, 0x21, 0x4e,
    0x42, 0x04, 0x00, 0xf1, 0xa1, 0xff, 0xff, 0x54,
    0x00, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6
};

static const uint8_t PROVED_SCALE_40B[40] = {
    0x04, 0x04, 0x04, 0x4e, 0x03, 0x01, 0x00, 0xb4,
    0x21, 0x04, 0xc1, 0x3c, 0x42, 0x04, 0xc1, 0x3c,
    0x21, 0xdc, 0x24, 0x6e, 0x21, 0xdc, 0x22, 0x6e,
    0x01, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1,
    0x41, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static void scalar_sq4(float acc[4], const float *x, size_t n_blocks) {
    for (size_t k = 0; k < n_blocks; k++) {
        for (int i = 0; i < 4; i++) {
            float v = x[4 * k + (size_t)i];
            acc[i] = fmaf(v, v, acc[i]);
        }
    }
}

static void scalar_scale4(float *out, const float *x, const float *w, size_t n_vec4, float inv_rms) {
    for (size_t k = 0; k < n_vec4 * 4; k++) {
        out[k] = (x[k] * inv_rms) * w[k];
    }
}

int main(void) {
    const uint8_t *m_sq = (const uint8_t *)(uintptr_t)&as_if_rmsnorm_sq_neon_loop;
    const uint8_t *m_sc = (const uint8_t *)(uintptr_t)&as_if_rmsnorm_scale_neon_loop;
    int sq_byte_diffs = 0, sc_byte_diffs = 0;
    for (int i = 0; i < 32; i++) if (m_sq[i] != PROVED_SQ_32B[i]) sq_byte_diffs++;
    for (int i = 0; i < 40; i++) if (m_sc[i] != PROVED_SCALE_40B[i]) sc_byte_diffs++;

    const size_t ns[6] = { 0, 1, 2, 7, 32, 256 };
    float x[1024], w[1024], out_g[1024], out_r[1024];
    uint32_t rng = 0x2468ACE1u;
    for (int i = 0; i < 1024; i++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        x[i] = ((float)(int32_t)rng) * (1.0f / 536870912.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        w[i] = 0.5f + ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
    }

    int sq_bit_diffs = 0, sc_bit_diffs = 0;
    uint64_t h_sq = 14695981039346656037ULL;
    uint64_t h_sc = 14695981039346656037ULL;
    for (int t = 0; t < 6; t++) {
        float acc_g[4] = { 0.125f, 0.25f, 0.5f, 1.0f };
        float acc_r[4] = { 0.125f, 0.25f, 0.5f, 1.0f };
        as_if_rmsnorm_sq_neon_loop(acc_g, x, ns[t]);
        scalar_sq4(acc_r, x, ns[t]);
        for (int i = 0; i < 4; i++) {
            if (f2u(acc_g[i]) != f2u(acc_r[i])) sq_bit_diffs++;
            h_sq ^= (uint64_t)f2u(acc_g[i]); h_sq *= 1099511628211ULL;
        }
        float inv_rms = 0.37139067f;
        as_if_rmsnorm_scale_neon_loop(out_g, x, w, ns[t], inv_rms);
        scalar_scale4(out_r, x, w, ns[t], inv_rms);
        for (size_t i = 0; i < ns[t] * 4; i++) {
            if (f2u(out_g[i]) != f2u(out_r[i])) sc_bit_diffs++;
            h_sc ^= (uint64_t)f2u(out_g[i]); h_sc *= 1099511628211ULL;
        }
    }

    /* Quick single-core timing on 4096 floats (1024 vec4) x 10000 iters */
    const size_t NB = 1024;
    float *bx = (float *)malloc(NB * 4 * sizeof(float));
    float *bw = (float *)malloc(NB * 4 * sizeof(float));
    float *bo = (float *)malloc(NB * 4 * sizeof(float));
    for (size_t i = 0; i < NB * 4; i++) { bx[i] = x[i & 1023]; bw[i] = w[i & 1023]; }
    float bacc[4] = {0, 0, 0, 0};
    for (int it = 0; it < 200; it++) {
        as_if_rmsnorm_sq_neon_loop(bacc, bx, NB);
        as_if_rmsnorm_scale_neon_loop(bo, bx, bw, NB, 0.37139067f);
    }
    uint64_t t0 = now_ns();
    for (int it = 0; it < 10000; it++) as_if_rmsnorm_sq_neon_loop(bacc, bx, NB);
    uint64_t t1 = now_ns();
    for (int it = 0; it < 10000; it++) as_if_rmsnorm_scale_neon_loop(bo, bx, bw, NB, 0.37139067f);
    uint64_t t2 = now_ns();

    double ns_sq = (double)(t1 - t0) / (10000.0 * (double)(NB * 4));
    double ns_sc = (double)(t2 - t1) / (10000.0 * (double)(NB * 4));
    printf("arm64_rmsnorm_neon: mapped_diffs=(%d/32, %d/40) bit_diffs=(%d/24, %d/1192) "
           "hash_sq=%016llx hash_scale=%016llx sq=%.4f ns/el scale=%.4f ns/el\n",
           sq_byte_diffs, sc_byte_diffs, sq_bit_diffs, sc_bit_diffs,
           (unsigned long long)h_sq, (unsigned long long)h_sc, ns_sq, ns_sc);
    free(bx); free(bw); free(bo);
    return (sq_byte_diffs || sc_byte_diffs || sq_bit_diffs || sc_bit_diffs) ? 1 : 0;
}
