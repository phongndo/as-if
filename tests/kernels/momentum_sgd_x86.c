#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_momentum_sgd16_avx512(
    float *w_out, float *v_out,
    const float *w_in, const float *v_in, const float *g,
    float mu, float lr);
extern const uint8_t as_if_momentum_sgd16_avx512_end[];

static const uint8_t EXP_BYTES[70] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd8, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe1,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x09,
    0x62, 0xd1, 0x7c, 0x48, 0x10, 0x10, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x74, 0x48, 0x58, 0xca, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e,
    0x62, 0xf1, 0x5c, 0x48, 0x59, 0xd1, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0xc5, 0xf8, 0x77, 0xc3
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_momentum_sgd16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_momentum_sgd16_avx512,
                                  (uintptr_t)as_if_momentum_sgd16_avx512_end);
        return 1;
    }
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_momentum_sgd16_avx512;
    size_t fn_len = (size_t)(as_if_momentum_sgd16_avx512_end - fn_start);
    int bdiff = (fn_len != 70);
    for (size_t i = 0; i < 70 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    /* 1. FMA stationarity-breakdown refutation */
    float mu_w = u2f(0x3f666666u), lr_w = u2f(0x3f800000u);
    float wa[16], va[16], ga[16], wo[16], vo[16];
    for (int i = 0; i < 16; ++i) {
        wa[i] = u2f(0x33800000u);
        va[i] = u2f(0x3f800001u);
        ga[i] = u2f(0xbf666668u);
    }
    as_if_momentum_sgd16_avx512(wo, vo, wa, va, ga, mu_w, lr_w);
    float v_fma = fmaf(mu_w, va[0], ga[0]);
    float w_fma = wa[0] - lr_w * v_fma;
    int fma_ok = (f2u(vo[0]) == 0x00000000u && f2u(wo[0]) == 0x33800000u &&
                  f2u(v_fma) == 0xb24cccd0u && f2u(w_fma) == 0x3399999au);

    /* 2. Canonical 2048-element differential test + FNV-1a hash */
    enum { N = 2048 };
    float w_in[N], v_in[N], g[N], w_out[N], v_out[N];
    float mu = 0.9f, lr = 0.01f;
    uint32_t rng = 0x29292929u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        w_in[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.5f;
        rng = rng * 1664525u + 1013904223u;
        v_in[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 1.5f;
        rng = rng * 1664525u + 1013904223u;
        g[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 0.5f;
    }
    for (int i = 0; i < N; i += 16)
        as_if_momentum_sgd16_avx512(w_out + i, v_out + i, w_in + i, v_in + i, g + i, mu, lr);
    int diffs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float vr = (mu * v_in[i]) + g[i];
        float wr = w_in[i] - (lr * vr);
        if (f2u(v_out[i]) != f2u(vr) || f2u(w_out[i]) != f2u(wr)) ++diffs;
        hash ^= (uint64_t)f2u(v_out[i]); hash *= 1099511628211ULL;
        hash ^= (uint64_t)f2u(w_out[i]); hash *= 1099511628211ULL;
    }

    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it)
        for (int i = 0; i < N; i += 16)
            as_if_momentum_sgd16_avx512(w_out + i, v_out + i, w_in + i, v_in + i, g + i, mu, lr);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("momentum-sgd-x86: live_bytes=%zu/70 diffs=%d | fma_stat_refute=%s (unfused=%08x/%08x fma=%08x/%08x) | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, fma_ok ? "PASS" : "FAIL", f2u(vo[0]), f2u(wo[0]), f2u(v_fma), f2u(w_fma),
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !fma_ok || diffs) ? 1 : 0;
}
