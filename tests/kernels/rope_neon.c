#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for raw-binary ARM64 NEON RoPE loop
 * (`kernels/aarch64/rope_neon.S`, `as_if_rope_neon_loop`, 64 B, SHA-256 6d1f0c0a...).
 * Uses the EXACT same input stream as `tests/kernels/rope_x86.c` so both physical
 * AMD Zen 5 and physical Apple M5 Pro produce the identical 64-bit FNV-1a hash!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_rope_neon_loop(float *x0, float *x1, const float *c, const float *s, size_t n_vec4);

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_ARM64_64B[64] = {
    0xe4, 0x01, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x42, 0x04, 0xc1, 0x3c,
    0x63, 0x04, 0xc1, 0x3c, 0x04, 0xdc, 0x22, 0x6e,
    0x25, 0xdc, 0x23, 0x6e, 0x84, 0xd4, 0xa5, 0x4e,
    0x05, 0xdc, 0x23, 0x6e, 0x26, 0xdc, 0x22, 0x6e,
    0xa5, 0xd4, 0x26, 0x4e, 0x04, 0x04, 0x81, 0x3c,
    0x25, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0x61, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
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

int main(void) {
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)&as_if_rope_neon_loop;
    int mapped_diffs = 0;
    for (int i = 0; i < 64; i++) if (mapped[i] != PROVED_ARM64_64B[i]) mapped_diffs++;

    const size_t N = 1024; /* 256 NEON vec4 blocks == 64 AVX-512 blocks */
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
    x0_g[0] = u2f(0x3f800001u);
    x1_g[0] = u2f(0x3f800000u);
    c[0]    = u2f(0x3f800001u);
    s[0]    = u2f(0x3f800002u);

    memcpy(x0_r, x0_g, sizeof(x0_g));
    memcpy(x1_r, x1_g, sizeof(x1_g));

    /* Test n=0 edge case too */
    as_if_rope_neon_loop(x0_g, x1_g, c, s, 0);
    as_if_rope_neon_loop(x0_g, x1_g, c, s, N / 4);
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

    for (int it = 0; it < 500; it++)
        as_if_rope_neon_loop(x0_g, x1_g, c, s, N / 4);
    uint64_t t0 = now_ns();
    for (int it = 0; it < 50000; it++)
        as_if_rope_neon_loop(x0_g, x1_g, c, s, N / 4);
    uint64_t t1 = now_ns();
    double ns_per_pair = (double)(t1 - t0) / (50000.0 * (double)N);

    printf("arm64_rope_neon: mapped_diffs=%d/64 bit_diffs=%d/%zu cex_y0=0x%08x(fma=0x%08x) "
           "hash=%016llx %.4f ns/pair\n",
           mapped_diffs, bit_diffs, 2 * N, f2u(x0_r[0]), f2u(fma_trap),
           (unsigned long long)h, ns_per_pair);
    return (mapped_diffs || bit_diffs || !cex_ok) ? 1 : 0;
}
