#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for raw-ELF x86-64 AVX-512F Cooley-Tukey
 * Radix-2 FFT Butterfly (`kernels/x86_64/fft_bfly.S`, 124 B, SHA-256 8f03ef05...).
 * Proved in `AsIf/X86/FFTBfly.lean` & `AsIf/RISCV/FFTBflyRVV.lean` to match
 * ARM64 NEON (`AsIf.AArch64.FFTBflyNEON`) and RISC-V RVV 1.0 VLA bit-for-bit!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "live.h"

#pragma STDC FP_CONTRACT OFF

extern void as_if_fft_bfly16_avx512(float *ar, float *ai, float *br, float *bi,
                                    const float *wr, const float *wi);
extern const uint8_t as_if_fft_bfly16_avx512_end[];

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_X86_124B[124] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48,
    0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xd1, 0x7c, 0x48, 0x10, 0x20, 0x62, 0xd1,
    0x7c, 0x48, 0x10, 0x29, 0x62, 0xf1, 0x6c, 0x48,
    0x59, 0xf4, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xfd,
    0x62, 0xf1, 0x4c, 0x48, 0x5c, 0xf7, 0x62, 0xf1,
    0x6c, 0x48, 0x59, 0xfd, 0x62, 0x71, 0x64, 0x48,
    0x59, 0xc4, 0x62, 0xd1, 0x44, 0x48, 0x58, 0xf8,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xd6, 0x62, 0xf1,
    0x7c, 0x48, 0x5c, 0xc6, 0x62, 0xf1, 0x74, 0x48,
    0x58, 0xdf, 0x62, 0xf1, 0x74, 0x48, 0x5c, 0xcf,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x17, 0x62, 0xf1,
    0x7c, 0x48, 0x11, 0x1e, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x09,
    0xc5, 0xf8, 0x77, 0xc3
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

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0 && strcmp(argv[2], "as_if_fft_bfly16_avx512") == 0) {
        return dump_live_text((uintptr_t)&as_if_fft_bfly16_avx512, (uintptr_t)as_if_fft_bfly16_avx512_end);
    }

    const uint8_t *mapped = (const uint8_t *)(uintptr_t)&as_if_fft_bfly16_avx512;
    int mapped_diffs = 0;
    for (int i = 0; i < 124; i++) if (mapped[i] != PROVED_X86_124B[i]) mapped_diffs++;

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
    /* Inject FMA-contraction counterexample at lane 0: br=wr=1+2^-23, bi=1, wi=1+2^-22, ar=0 */
    ar_g[0] = 0.0f; ai_g[0] = 0.0f;
    br_g[0] = u2f(0x3f800001u); bi_g[0] = u2f(0x3f800000u);
    wr[0]   = u2f(0x3f800001u); wi[0]   = u2f(0x3f800002u);

    memcpy(ar_r, ar_g, sizeof(ar_g)); memcpy(ai_r, ai_g, sizeof(ai_g));
    memcpy(br_r, br_g, sizeof(br_g)); memcpy(bi_r, bi_g, sizeof(bi_g));

    for (size_t off = 0; off < N; off += 16)
        as_if_fft_bfly16_avx512(ar_g + off, ai_g + off, br_g + off, bi_g + off, wr + off, wi + off);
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
        for (size_t off = 0; off < N; off += 16)
            as_if_fft_bfly16_avx512(ar_g + off, ai_g + off, br_g + off, bi_g + off, wr + off, wi + off);
    uint64_t t0 = now_ns();
    for (int it = 0; it < 50000; it++)
        for (size_t off = 0; off < N; off += 16)
            as_if_fft_bfly16_avx512(ar_g + off, ai_g + off, br_g + off, bi_g + off, wr + off, wi + off);
    uint64_t t1 = now_ns();
    double ns_per_bfly = (double)(t1 - t0) / (50000.0 * (double)N);

    printf("x86_fft_bfly16_avx512: mapped_diffs=%d/124 bit_diffs=%d/%zu cex_ar0=0x%08x hash=%016llx %.4f ns/bfly\n",
           mapped_diffs, bit_diffs, 4 * N, f2u(ar_r[0]), (unsigned long long)h, ns_per_bfly);
    return (mapped_diffs || bit_diffs || !cex_ok) ? 1 : 0;
}
