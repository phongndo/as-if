/* Live-pinned Apple M5 Pro ARM64 NEON verification & benchmark for our 12th
 * 3-ISA Raw-ELF Equivalence Pillar: Strictly-Unfused Deterministic Compensated SGD
 * Parameter Update (`as_if_comp_sgd_neon_loop`, 72 B, `AsIf/AArch64/CompSGDNEON.lean`).
 */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_comp_sgd_neon_loop(float *w, float *c, const float *g,
                                     size_t n_blocks, float neg_lr);

static const uint8_t EXPECTED_BYTES[72] = {
    0x23, 0x02, 0x00, 0xb4, 0x07, 0x04, 0x04, 0x4e, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x42, 0x04, 0xc1, 0x3c, 0xe2, 0xdc, 0x22, 0x6e,
    0x42, 0xd4, 0x21, 0x4e, 0x03, 0xd4, 0x22, 0x4e, 0x64, 0xd4, 0xa0, 0x4e,
    0x65, 0xd4, 0xa4, 0x4e, 0x00, 0xd4, 0xa5, 0x4e, 0x42, 0xd4, 0xa4, 0x4e,
    0x00, 0xd4, 0x22, 0x4e, 0x03, 0x04, 0x81, 0x3c, 0x20, 0x04, 0x81, 0x3c,
    0x63, 0x04, 0x00, 0xf1, 0x41, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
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
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)as_if_comp_sgd_neon_loop;
    int byte_diffs = 0;
    for (int i = 0; i < 72; ++i)
        if (mapped[i] != EXPECTED_BYTES[i]) ++byte_diffs;

    float tw[4], tc[4], tg[4];
    const float neg_lr_tiny = u2f(0xb2800000u);
    for (int i = 0; i < 4; ++i) { tw[i] = 1.0f; tc[i] = 0.0f; tg[i] = 1.0f; }
    as_if_comp_sgd_neon_loop(tw, tc, tg, 1, neg_lr_tiny);
    float naive_w = 1.0f + (neg_lr_tiny * 1.0f);
    if (f2u(tw[0]) != 0x3f800000u || f2u(tc[0]) != 0xb2800000u || f2u(naive_w) != 0x3f800000u) {
        fprintf(stderr, "FAIL vanishing-grad witness: w=%08x c=%08x naive=%08x\n",
                f2u(tw[0]), f2u(tc[0]), f2u(naive_w));
        return 1;
    }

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
    as_if_comp_sgd_neon_loop(w, c, g, N / 4, neg_lr);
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
    for (int rep = 0; rep < 20000; ++rep)
        as_if_comp_sgd_neon_loop(w, c, g, N / 4, neg_lr);
    double ns_el = (double)(now_ns() - t0) / (20000.0 * (double)N);
    printf("comp_sgd_neon_loop: mapped_diffs=%d/72 | bit_diffs=%d/%d | hash=%016llx | witness_c=0x%08x (naive stalls at 0x%08x) | %.4f ns/el\n",
           byte_diffs, diffs, N, (unsigned long long)h, f2u(tc[0]), f2u(naive_w), ns_el);
    return (byte_diffs == 0 && diffs == 0) ? 0 : 1;
}
