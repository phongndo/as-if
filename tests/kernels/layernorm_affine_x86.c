/* Live-pinned AMD Zen 5 x86-64 AVX-512F verification & benchmark for our 10th
 * 3-ISA Raw-ELF Equivalence Pillar: LayerNorm Pass-3 Exact Affine Normalization
 * (`as_if_ln_affine16_avx512`, 64 B, `AsIf/X86/LayerNormAffine.lean`).
 */
#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_ln_affine16_avx512(float *out, const float *x, const float *gamma,
                                     const float *beta, float mu, float inv_std);
extern char as_if_ln_affine16_avx512_end[];

static const uint8_t EXPECTED_BYTES[64] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x11, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc4,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc5, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc2, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t rng_next(uint32_t *s) {
    uint32_t x = *s;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    *s = x;
    return x;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_ln_affine16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_ln_affine16_avx512, (uintptr_t)as_if_ln_affine16_avx512_end);
        return 2;
    }

    const uint8_t *mapped = (const uint8_t *)(uintptr_t)as_if_ln_affine16_avx512;
    int byte_diffs = 0;
    for (int i = 0; i < 64; ++i)
        if (mapped[i] != EXPECTED_BYTES[i]) ++byte_diffs;

    /* 1. FMA-contraction counterexample witness (AsIf.X86.LayerNormAffine) */
    float tx[16], tg[16], tb[16], to[16];
    for (int i = 0; i < 16; ++i) {
        tx[i] = u2f(0x3f800002u);
        tg[i] = u2f(0x3f800002u);
        tb[i] = u2f(0xbf800000u);
    }
    as_if_ln_affine16_avx512(to, tx, tg, tb, 0.0f, 1.0f);
    uint32_t got_trap = f2u(to[0]);
    uint32_t fma_trap = f2u(fmaf((tx[0] - 0.0f) * 1.0f, tg[0], tb[0]));
    if (got_trap != 0x35000000u || fma_trap != 0x35000001u) {
        fprintf(stderr, "FAIL FMA trap: got=%08x fma=%08x\n", got_trap, fma_trap);
        return 1;
    }

    /* 2. Canonical 2,048-element cross-silicon bit-exact check */
    enum { N = 2048 };
    float x[N], g[N], b[N], out[N], ref[N];
    uint32_t seed = 0x51a7c93du;
    for (int i = 0; i < N; ++i) {
        x[i] = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.001953125f;
        g[i] = 0.5f + (float)(rng_next(&seed) & 0xfffu) * 0.000244140625f;
        b[i] = (float)((int32_t)(rng_next(&seed) & 0xfffu) - 2048) * 0.00048828125f;
    }
    const float mu = -0.3125f;
    const float inv_std = 0.7314453125f;
    for (int i = 0; i < N; i += 16)
        as_if_ln_affine16_avx512(out + i, x + i, g + i, b + i, mu, inv_std);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float d = x[i] - mu;
        float n = d * inv_std;
        float s = n * g[i];
        ref[i] = s + b[i];
        if (f2u(out[i]) != f2u(ref[i])) ++diffs;
        h ^= f2u(out[i]);
        h *= 1099511628211ULL;
    }

    /* 3. Microbenchmark */
    uint64_t t0 = now_ns();
    for (int rep = 0; rep < 20000; ++rep) {
        for (int i = 0; i < N; i += 16)
            as_if_ln_affine16_avx512(out + i, x + i, g + i, b + i, mu, inv_std);
    }
    double ns_el = (double)(now_ns() - t0) / (20000.0 * (double)N);
    printf("ln_affine16_avx512: mapped_diffs=%d/64 | bit_diffs=%d/%d | hash=%016llx | trap=0x%08x (vs FMA 0x%08x) | %.4f ns/el\n",
           byte_diffs, diffs, N, (unsigned long long)h, got_trap, fma_trap, ns_el);
    return (byte_diffs == 0 && diffs == 0) ? 0 : 1;
}
