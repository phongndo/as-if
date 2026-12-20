/* Live-pinned Apple M5 Pro ARM64 NEON verification & benchmark for our 10th
 * 3-ISA Raw-ELF Equivalence Pillar: LayerNorm Pass-3 Exact Affine Normalization
 * (`as_if_ln_affine_neon_loop`, 56 B, `AsIf/AArch64/LayerNormAffineNEON.lean`).
 */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_ln_affine_neon_loop(float *out, const float *x, const float *gamma,
                                      const float *beta, size_t n_blocks,
                                      float mu, float inv_std);

static const uint8_t EXPECTED_BYTES[56] = {
    0xa4, 0x01, 0x00, 0xb4, 0x04, 0x04, 0x04, 0x4e, 0x25, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c, 0x62, 0x04, 0xc1, 0x3c,
    0x00, 0xd4, 0xa4, 0x4e, 0x00, 0xdc, 0x25, 0x6e, 0x00, 0xdc, 0x21, 0x6e,
    0x00, 0xd4, 0x22, 0x4e, 0x00, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0xe1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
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

int main(void) {
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)as_if_ln_affine_neon_loop;
    int byte_diffs = 0;
    for (int i = 0; i < 56; ++i)
        if (mapped[i] != EXPECTED_BYTES[i]) ++byte_diffs;

    float tx[4], tg[4], tb[4], to[4];
    for (int i = 0; i < 4; ++i) {
        tx[i] = u2f(0x3f800002u);
        tg[i] = u2f(0x3f800002u);
        tb[i] = u2f(0xbf800000u);
    }
    as_if_ln_affine_neon_loop(to, tx, tg, tb, 1, 0.0f, 1.0f);
    uint32_t got_trap = f2u(to[0]);
    uint32_t fma_trap = f2u(fmaf((tx[0] - 0.0f) * 1.0f, tg[0], tb[0]));
    if (got_trap != 0x35000000u || fma_trap != 0x35000001u) {
        fprintf(stderr, "FAIL FMA trap: got=%08x fma=%08x\n", got_trap, fma_trap);
        return 1;
    }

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
    as_if_ln_affine_neon_loop(out, x, g, b, N / 4, mu, inv_std);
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

    uint64_t t0 = now_ns();
    for (int rep = 0; rep < 20000; ++rep)
        as_if_ln_affine_neon_loop(out, x, g, b, N / 4, mu, inv_std);
    double ns_el = (double)(now_ns() - t0) / (20000.0 * (double)N);
    printf("ln_affine_neon_loop: mapped_diffs=%d/56 | bit_diffs=%d/%d | hash=%016llx | trap=0x%08x (vs FMA 0x%08x) | %.4f ns/el\n",
           byte_diffs, diffs, N, (unsigned long long)h, got_trap, fma_trap, ns_el);
    return (byte_diffs == 0 && diffs == 0) ? 0 : 1;
}
