#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for raw-ELF x86-64 AVX-512F RoPE
 * (`kernels/x86_64/rope.S`, `as_if_rope16_avx512`, 76 B, SHA-256 2f012f03...).
 * Proved in `AsIf/X86/RoPE.lean` & `AsIf/RISCV/RoPERVV.lean` to match
 * ARM64 NEON (`AsIf.AArch64.RoPENEON`) and RISC-V RVV 1.0 VLA bit-for-bit!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "live.h"

#pragma STDC FP_CONTRACT OFF

extern void as_if_rope16_avx512(float *x0, float *x1, const float *c, const float *s);
extern const uint8_t as_if_rope16_avx512_end[];

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_X86_76B[76] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48,
    0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe2, 0x62, 0xf1,
    0x74, 0x48, 0x59, 0xeb, 0x62, 0xf1, 0x5c, 0x48,
    0x5c, 0xe5, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xeb,
    0x62, 0xf1, 0x74, 0x48, 0x59, 0xf2, 0x62, 0xf1,
    0x54, 0x48, 0x58, 0xee, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x27, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x2e,
    0xc5, 0xf8, 0x77, 0xc3
};

static void scalar_rope(float *x0, float *x1, const float *c, const float *s, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float a = x0[i], b = x1[i], ci = c[i], si = s[i];
        float p0 = a * ci, p1 = b * si;
        float q0 = a * si, q1 = b * ci;
        x0[i] = p0 - p1;
        x1[i] = q0 + q1;
    }
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0 && strcmp(argv[2], "as_if_rope16_avx512") == 0) {
        return dump_live_text((uintptr_t)&as_if_rope16_avx512, (uintptr_t)as_if_rope16_avx512_end);
    }
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)&as_if_rope16_avx512;
    int mapped_diffs = 0;
    for (int i = 0; i < 76; i++) if (mapped[i] != PROVED_X86_76B[i]) mapped_diffs++;

    const size_t N = 1024; /* 64 AVX-512 blocks == 256 NEON blocks */
    float x0_g[1024], x1_g[1024], x0_r[1024], x1_r[1024], c[1024], s[1024];
    uint32_t rng = 0x51A7BEEFu;
    for (size_t i = 0; i < N; i++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        x0_g[i] = ((float)(int32_t)rng) * (1.0f / 536870912.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        x1_g[i] = ((float)(int32_t)rng) * (1.0f / 536870912.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        c[i] = ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        s[i] = ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
    }
    /* Inject the formally proved FMA-contraction counterexample at lane 0! */
    x0_g[0] = u2f(0x3f800001u);
    x1_g[0] = u2f(0x3f800000u);
    c[0]    = u2f(0x3f800001u);
    s[0]    = u2f(0x3f800002u);

    memcpy(x0_r, x0_g, sizeof(x0_g));
    memcpy(x1_r, x1_g, sizeof(x1_g));

    for (size_t off = 0; off < N; off += 16)
        as_if_rope16_avx512(x0_g + off, x1_g + off, c + off, s + off);
    scalar_rope(x0_r, x1_r, c, s, N);

    int bit_diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < N; i++) {
        if (f2u(x0_g[i]) != f2u(x0_r[i])) bit_diffs++;
        if (f2u(x1_g[i]) != f2u(x1_r[i])) bit_diffs++;
        h ^= (uint64_t)f2u(x0_g[i]); h *= 1099511628211ULL;
        h ^= (uint64_t)f2u(x1_g[i]); h *= 1099511628211ULL;
    }
    int cex_ok = (f2u(x0_g[0]) == 0x00000000u);
    float fma_trap = fmaf(u2f(0x3f800001u), u2f(0x3f800001u), -(u2f(0x3f800000u) * u2f(0x3f800002u)));

    /* Single-core throughput benchmark on 1024 complex pairs (2048 floats) x 50000 iters */
    for (int it = 0; it < 500; it++)
        for (size_t off = 0; off < N; off += 16)
            as_if_rope16_avx512(x0_g + off, x1_g + off, c + off, s + off);
    uint64_t t0 = now_ns();
    for (int it = 0; it < 50000; it++)
        for (size_t off = 0; off < N; off += 16)
            as_if_rope16_avx512(x0_g + off, x1_g + off, c + off, s + off);
    uint64_t t1 = now_ns();
    double ns_per_pair = (double)(t1 - t0) / (50000.0 * (double)N);

    printf("x86_rope16_avx512: mapped_diffs=%d/76 bit_diffs=%d/%zu cex_y0=0x%08x(fma=0x%08x) "
           "hash=%016llx %.4f ns/pair\n",
           mapped_diffs, bit_diffs, 2 * N, f2u(x0_r[0]), f2u(fma_trap),
           (unsigned long long)h, ns_per_pair);
    return (mapped_diffs || bit_diffs || !cex_ok) ? 1 : 0;
}
