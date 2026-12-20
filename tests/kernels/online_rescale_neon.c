#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for the raw-binary 40-byte ARM64 NEON
 * Power-of-Two Online Softmax / FlashAttention Rescale-Add kernel
 * (`kernels/aarch64/online_rescale_neon.S`), proved in
 * `AsIf/AArch64/OnlineRescaleNEON.lean` to match x86-64 AVX-512F
 * `VSCALEFPS + VADDPS` (`AsIf.X86.OnlineRescale`, 40 B) and RISC-V RVV 1.0
 * `VFMUL.VV + VFADD.VV` (`AsIf.RISCV.OnlineRescaleRVV`, 30 B) bit-for-bit!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_online_rescale_neon_loop(float *acc, const float *tile, size_t n_vec4, float scale_pow2);

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_40B[40] = {
    0x02, 0x04, 0x04, 0x4e, 0x02, 0x01, 0x00, 0xb4,
    0x00, 0x00, 0xc0, 0x3d, 0x21, 0x04, 0xc1, 0x3c,
    0x00, 0xdc, 0x22, 0x6e, 0x00, 0xd4, 0x21, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x42, 0x04, 0x00, 0xf1,
    0x41, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

int main(void) {
    /* 1. Live-pin mapped executable bytes against Lean-proved 40-byte sequence */
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)&as_if_online_rescale_neon_loop;
    int byte_diffs = 0;
    for (int i = 0; i < 40; i++) if (mapped[i] != PROVED_40B[i]) byte_diffs++;

    /* 2. Differential bit-exact check + 1-pass vs 2-pass FlashAttention tile invariance */
    const size_t ns[6] = { 0, 1, 2, 7, 32, 256 };
    float init_acc[1024], tile1[1024], tile2[1024];
    uint32_t rng = 0x2468ACE1u;
    for (int i = 0; i < 1024; i++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        init_acc[i] = 1.0f + ((float)(rng & 0xffffu) / 65536.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        tile1[i] = 0.5f + ((float)(rng & 0xffffu) / 65536.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        tile2[i] = 0.25f + ((float)(rng & 0xffffu) / 65536.0f);
    }

    int bit_diffs = 0, twopass_diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    const int s1 = 3, s2 = 5;
    const float sc1 = u2f((uint32_t)(127 - s1) << 23);
    const float sc2 = u2f((uint32_t)(127 - s2) << 23);
    const float sc12 = u2f((uint32_t)(127 - (s1 + s2)) << 23);

    for (int t = 0; t < 6; t++) {
        size_t n = ns[t];
        float acc_g[1024], acc_r[1024];
        memcpy(acc_g, init_acc, sizeof(acc_g));
        memcpy(acc_r, init_acc, sizeof(acc_r));

        /* 1-pass online rescale: step 1 (shift s1) then step 2 (shift s2) */
        as_if_online_rescale_neon_loop(acc_g, tile1, n, sc1);
        as_if_online_rescale_neon_loop(acc_g, tile2, n, sc2);

        /* Scalar exact 1-pass reference + 2-pass global reference */
        for (size_t i = 0; i < 4 * n; i++) {
            float a1 = acc_r[i] * sc1 + tile1[i];
            float a2 = a1 * sc2 + tile2[i];
            float tp = (init_acc[i] * sc12 + tile1[i] * sc2) + tile2[i];
            if (f2u(acc_g[i]) != f2u(a2)) bit_diffs++;
            if (f2u(acc_g[i]) != f2u(tp)) twopass_diffs++;
            h ^= (uint64_t)f2u(acc_g[i]); h *= 1099511628211ULL;
        }
    }

    /* 3. Throughput benchmark (N = 65,536 elements, 400 reps) */
    enum { N_B = 65536, REPS = 400 };
    float *ba = (float *)malloc(N_B * sizeof(float));
    float *bt = (float *)malloc(N_B * sizeof(float));
    for (int i = 0; i < N_B; i++) { ba[i] = init_acc[i & 1023]; bt[i] = tile1[i & 1023]; }
    volatile float sink = 0.0f;
    uint64_t t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
        as_if_online_rescale_neon_loop(ba, bt, N_B / 4, sc1);
        sink += ba[0];
    }
    double ns_neon = (double)(now_ns() - t0) / ((double)N_B * REPS);
    free(ba); free(bt);

    printf("online-rescale-neon (raw-binary 40B ARM64 NEON): mapped_40B_diffs=%d/40  "
           "bit_diffs=%d/1192  twopass_diffs=%d/1192  hash=%016llx\n",
           byte_diffs, bit_diffs, twopass_diffs, (unsigned long long)h);
    printf("  bench(N=65536): neon=%.4f ns/el [sink=%.2f]\n", ns_neon, (double)sink);
    return (byte_diffs == 0 && bit_diffs == 0 && twopass_diffs == 0) ? 0 : 1;
}
