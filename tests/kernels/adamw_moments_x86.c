/* Live-pinned AMD Zen 5 x86-64 AVX-512F verification & benchmark for our 13th
 * 3-ISA Raw-ELF Equivalence Pillar: Strictly-Unfused Deterministic AdamW First & Second
 * Moment EMA Update (`as_if_adamw_moments16_avx512`, 100 B, `AsIf/X86/AdamWMoments.lean`).
 */
#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_adamw_moments16_avx512(float *m, float *v, const float *g,
                                         float b1, float om1, float b2, float om2);
extern char as_if_adamw_moments16_avx512_end[];

static const uint8_t EXPECTED_BYTES[100] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe9,
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xf2, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xfb,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x5c, 0x48, 0x59, 0xc0,
    0x62, 0xf1, 0x54, 0x48, 0x59, 0xda, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc3,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xd2, 0x62, 0xf1, 0x4c, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x44, 0x48, 0x59, 0xd2, 0x62, 0xf1, 0x74, 0x48, 0x58, 0xca,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e,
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
        if (strcmp(argv[2], "as_if_adamw_moments16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_adamw_moments16_avx512,
                                  (uintptr_t)as_if_adamw_moments16_avx512_end);
        return 2;
    }

    const uint8_t *mapped = (const uint8_t *)(uintptr_t)as_if_adamw_moments16_avx512;
    int byte_diffs = 0;
    for (int i = 0; i < 100; ++i)
        if (mapped[i] != EXPECTED_BYTES[i]) ++byte_diffs;

    /* 1. FMA-contraction counterexample witness */
    float tm[16], tv[16], tg[16];
    const float b1_t = u2f(0x3f800002u), om1_t = -1.0f;
    for (int i = 0; i < 16; ++i) { tm[i] = b1_t; tv[i] = b1_t; tg[i] = 1.0f; }
    as_if_adamw_moments16_avx512(tm, tv, tg, b1_t, om1_t, b1_t, om1_t);
    uint32_t got_trap = f2u(tm[0]);
    uint32_t fma_trap = f2u(fmaf(b1_t, b1_t, om1_t * 1.0f));
    if (got_trap != 0x35000000u || fma_trap != 0x35000001u) {
        fprintf(stderr, "FAIL FMA trap: got=%08x fma=%08x\n", got_trap, fma_trap);
        return 1;
    }

    /* 2. Canonical 2,048-element cross-silicon bit-exact check (both m & v!) */
    enum { N = 2048 };
    float m[N], m0[N], v[N], v0[N], g[N];
    uint32_t seed = 0x8a4d2c7bu;
    for (int i = 0; i < N; ++i) {
        m0[i] = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.001953125f;
        v0[i] = (float)(rng_next(&seed) & 0xffffu) * 1e-6f;
        g[i]  = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.0009765625f;
        m[i]  = m0[i];
        v[i]  = v0[i];
    }
    const float b1 = 0.9f, om1 = 0.1f, b2 = 0.999f, om2 = 0.001f;
    for (int i = 0; i < N; i += 16)
        as_if_adamw_moments16_avx512(m + i, v + i, g + i, b1, om1, b2, om2);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float mn = (b1 * m0[i]) + (om1 * g[i]);
        float g2 = g[i] * g[i];
        float vn = (b2 * v0[i]) + (om2 * g2);
        if (f2u(m[i]) != f2u(mn) || f2u(v[i]) != f2u(vn)) ++diffs;
        h ^= f2u(m[i]); h *= 1099511628211ULL;
        h ^= f2u(v[i]); h *= 1099511628211ULL;
    }

    uint64_t t0 = now_ns();
    for (int rep = 0; rep < 20000; ++rep) {
        for (int i = 0; i < N; i += 16)
            as_if_adamw_moments16_avx512(m + i, v + i, g + i, b1, om1, b2, om2);
    }
    double ns_el = (double)(now_ns() - t0) / (20000.0 * (double)N);
    printf("adamw_moments16_avx512: mapped_diffs=%d/100 | bit_diffs=%d/%d | hash=%016llx | trap=0x%08x (vs FMA 0x%08x) | %.4f ns/el\n",
           byte_diffs, diffs, N, (unsigned long long)h, got_trap, fma_trap, ns_el);
    return (byte_diffs == 0 && diffs == 0) ? 0 : 1;
}
