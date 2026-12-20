/* Live-pinned AMD Zen 5 x86-64 AVX-512F verification & benchmark for our 12th
 * 3-ISA Raw-ELF Equivalence Pillar: Strictly-Unfused Deterministic Compensated SGD
 * Parameter Update (`as_if_comp_sgd16_avx512`, 88 B, `AsIf/X86/CompSGD.lean`).
 */
#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_comp_sgd16_avx512(float *w, float *c, const float *g, float neg_lr);
extern char as_if_comp_sgd16_avx512_end[];

static const uint8_t EXPECTED_BYTES[88] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xf8, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12,
    0x62, 0xf1, 0x44, 0x48, 0x59, 0xd2, 0x62, 0xf1, 0x6c, 0x48, 0x58, 0xd1,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xda, 0x62, 0xf1, 0x64, 0x48, 0x5c, 0xe0,
    0x62, 0xf1, 0x64, 0x48, 0x5c, 0xec, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc5,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd4, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x1f, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x06,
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
        if (strcmp(argv[2], "as_if_comp_sgd16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_comp_sgd16_avx512,
                                  (uintptr_t)as_if_comp_sgd16_avx512_end);
        return 2;
    }

    const uint8_t *mapped = (const uint8_t *)(uintptr_t)as_if_comp_sgd16_avx512;
    int byte_diffs = 0;
    for (int i = 0; i < 88; ++i)
        if (mapped[i] != EXPECTED_BYTES[i]) ++byte_diffs;

    /* 1. Tiny-LR gradient-vanishing counterexample witness */
    float tw[16], tc[16], tg[16];
    const float neg_lr_tiny = u2f(0xb2800000u); /* -2^-26 */
    for (int i = 0; i < 16; ++i) { tw[i] = 1.0f; tc[i] = 0.0f; tg[i] = 1.0f; }
    as_if_comp_sgd16_avx512(tw, tc, tg, neg_lr_tiny);
    float naive_w = 1.0f + (neg_lr_tiny * 1.0f);
    if (f2u(tw[0]) != 0x3f800000u || f2u(tc[0]) != 0xb2800000u || f2u(naive_w) != 0x3f800000u) {
        fprintf(stderr, "FAIL vanishing-grad witness: w=%08x c=%08x naive=%08x\n",
                f2u(tw[0]), f2u(tc[0]), f2u(naive_w));
        return 1;
    }

    /* 2. Canonical 2,048-element cross-silicon bit-exact check (both w & c!) */
    enum { N = 2048 };
    float w[N], w0[N], c[N], c0[N], g[N];
    uint32_t seed = 0x5c3a1f9du;
    for (int i = 0; i < N; ++i) {
        w0[i] = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.001953125f;
        c0[i] = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 1e-8f;
        g[i]  = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.0009765625f;
        w[i]  = w0[i];
        c[i]  = c0[i];
    }
    const float neg_lr = -0.0009765625f;
    for (int i = 0; i < N; i += 16)
        as_if_comp_sgd16_avx512(w + i, c + i, g + i, neg_lr);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float delta = neg_lr * g[i];
        float y = delta + c0[i];
        float wn = w0[i] + y;
        float v = wn - w0[i];
        float we = wn - v;
        float dw = w0[i] - we;
        float dy = y - v;
        float e = dw + dy;
        if (f2u(w[i]) != f2u(wn) || f2u(c[i]) != f2u(e)) ++diffs;
        h ^= f2u(w[i]); h *= 1099511628211ULL;
        h ^= f2u(c[i]); h *= 1099511628211ULL;
    }

    uint64_t t0 = now_ns();
    for (int rep = 0; rep < 20000; ++rep) {
        for (int i = 0; i < N; i += 16)
            as_if_comp_sgd16_avx512(w + i, c + i, g + i, neg_lr);
    }
    double ns_el = (double)(now_ns() - t0) / (20000.0 * (double)N);
    printf("comp_sgd16_avx512: mapped_diffs=%d/88 | bit_diffs=%d/%d | hash=%016llx | witness_c=0x%08x (naive stalls at 0x%08x) | %.4f ns/el\n",
           byte_diffs, diffs, N, (unsigned long long)h, f2u(tc[0]), f2u(naive_w), ns_el);
    return (byte_diffs == 0 && diffs == 0) ? 0 : 1;
}
