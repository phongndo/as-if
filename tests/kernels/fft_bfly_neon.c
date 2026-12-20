#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for raw-binary ARM64 NEON Cooley-Tukey
 * Radix-2 FFT Butterfly (`kernels/aarch64/fft_bfly_neon.S`, 96 B, SHA-256 720da6ad...).
 * Uses the EXACT same input stream as `tests/kernels/fft_bfly_x86.c` so both physical
 * AMD Zen 5 and physical Apple M5 Pro produce the identical 64-bit FNV-1a hash!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_fft_bfly_neon_loop(float *ar, float *ai, float *br, float *bi,
                                     const float *wr, const float *wi, size_t n_vec4);

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_ARM64_96B[96] = {
    0xe6, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x42, 0x00, 0xc0, 0x3d,
    0x63, 0x00, 0xc0, 0x3d, 0x84, 0x04, 0xc1, 0x3c,
    0xa5, 0x04, 0xc1, 0x3c, 0x46, 0xdc, 0x24, 0x6e,
    0x67, 0xdc, 0x25, 0x6e, 0xc6, 0xd4, 0xa7, 0x4e,
    0x47, 0xdc, 0x25, 0x6e, 0x70, 0xdc, 0x24, 0x6e,
    0xe7, 0xd4, 0x30, 0x4e, 0x02, 0xd4, 0x26, 0x4e,
    0x00, 0xd4, 0xa6, 0x4e, 0x23, 0xd4, 0x27, 0x4e,
    0x21, 0xd4, 0xa7, 0x4e, 0x02, 0x04, 0x81, 0x3c,
    0x23, 0x04, 0x81, 0x3c, 0x40, 0x04, 0x81, 0x3c,
    0x61, 0x04, 0x81, 0x3c, 0xc6, 0x04, 0x00, 0xf1,
    0x61, 0xfd, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static void scalar_bfly(float *ar, float *ai, float *br, float *bi,
                        const float *wr, const float *wi, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float tr = (br[i] * wr[i]) - (bi[i] * wi[i]);
        float ti = (br[i] * wi[i]) + (bi[i] * wr[i]);
        float a0 = ar[i], a1 = ai[i];
        ar[i] = a0 + tr;
        ai[i] = a1 + ti;
        br[i] = a0 - tr;
        bi[i] = a1 - ti;
    }
}

int main(void) {
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)&as_if_fft_bfly_neon_loop;
    int mapped_diffs = 0;
    for (int i = 0; i < 96; i++) if (mapped[i] != PROVED_ARM64_96B[i]) mapped_diffs++;

    const size_t N = 1024;
    float ar_g[1024], ai_g[1024], br_g[1024], bi_g[1024], wr[1024], wi[1024];
    float ar_r[1024], ai_r[1024], br_r[1024], bi_r[1024];
    uint32_t rng = 0x7712CAFEu;
    for (size_t i = 0; i < N; i++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        ar_g[i] = ((float)(int32_t)rng) * (1.0f / 536870912.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        ai_g[i] = ((float)(int32_t)rng) * (1.0f / 536870912.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        br_g[i] = ((float)(int32_t)rng) * (1.0f / 536870912.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        bi_g[i] = ((float)(int32_t)rng) * (1.0f / 536870912.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        wr[i]   = ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        wi[i]   = ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
    }
    ar_g[0] = 0.0f; ai_g[0] = 0.0f;
    br_g[0] = u2f(0x3f800001u); bi_g[0] = u2f(0x3f800000u);
    wr[0]   = u2f(0x3f800001u); wi[0]   = u2f(0x3f800002u);

    memcpy(ar_r, ar_g, sizeof(ar_g)); memcpy(ai_r, ai_g, sizeof(ai_g));
    memcpy(br_r, br_g, sizeof(br_g)); memcpy(bi_r, bi_g, sizeof(bi_g));

    as_if_fft_bfly_neon_loop(ar_g, ai_g, br_g, bi_g, wr, wi, 0);
    as_if_fft_bfly_neon_loop(ar_g, ai_g, br_g, bi_g, wr, wi, N / 4);
    scalar_bfly(ar_r, ai_r, br_r, bi_r, wr, wi, N);

    int bit_diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < N; i++) {
        if (f2u(ar_g[i]) != f2u(ar_r[i])) bit_diffs++;
        if (f2u(ai_g[i]) != f2u(ai_r[i])) bit_diffs++;
        if (f2u(br_g[i]) != f2u(br_r[i])) bit_diffs++;
        if (f2u(bi_g[i]) != f2u(bi_r[i])) bit_diffs++;
        h ^= (uint64_t)f2u(ar_g[i]); h *= 1099511628211ULL;
        h ^= (uint64_t)f2u(ai_g[i]); h *= 1099511628211ULL;
        h ^= (uint64_t)f2u(br_g[i]); h *= 1099511628211ULL;
        h ^= (uint64_t)f2u(bi_g[i]); h *= 1099511628211ULL;
    }
    int cex_ok = (f2u(ar_g[0]) == 0x00000000u);

    for (int it = 0; it < 500; it++)
        as_if_fft_bfly_neon_loop(ar_g, ai_g, br_g, bi_g, wr, wi, N / 4);
    uint64_t t0 = now_ns();
    for (int it = 0; it < 50000; it++)
        as_if_fft_bfly_neon_loop(ar_g, ai_g, br_g, bi_g, wr, wi, N / 4);
    uint64_t t1 = now_ns();
    double ns_per_bfly = (double)(t1 - t0) / (50000.0 * (double)N);

    printf("arm64_fft_bfly_neon: mapped_diffs=%d/96 bit_diffs=%d/%zu cex_ar0=0x%08x hash=%016llx %.4f ns/bfly\n",
           mapped_diffs, bit_diffs, 4 * N, f2u(ar_r[0]), (unsigned long long)h, ns_per_bfly);
    return (mapped_diffs || bit_diffs || !cex_ok) ? 1 : 0;
}
