#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_momentum_sgd_neon_loop(
    float *w_out, float *v_out,
    const float *w_in, const float *v_in, const float *g,
    size_t n_vec4, float mu, float lr);
extern const uint8_t as_if_momentum_sgd_neon_loop_end[];

static const uint8_t EXP_BYTES[60] = {
    0xc5, 0x01, 0x00, 0xb4, 0x03, 0x04, 0x04, 0x4e, 0x24, 0x04, 0x04, 0x4e,
    0x40, 0x04, 0xc1, 0x3c, 0x61, 0x04, 0xc1, 0x3c, 0x82, 0x04, 0xc1, 0x3c,
    0x61, 0xdc, 0x21, 0x6e, 0x21, 0xd4, 0x22, 0x4e, 0x21, 0x04, 0x81, 0x3c,
    0x82, 0xdc, 0x21, 0x6e, 0x00, 0xd4, 0xa2, 0x4e, 0x00, 0x04, 0x81, 0x3c,
    0xa5, 0x04, 0x00, 0xf1, 0xc1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_momentum_sgd_neon_loop;
    size_t fn_len = (size_t)(as_if_momentum_sgd_neon_loop_end - fn_start);
    int bdiff = (fn_len != 60);
    for (size_t i = 0; i < 60 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    float mu_w = u2f(0x3f666666u), lr_w = u2f(0x3f800000u);
    float wa[4] = { u2f(0x33800000u), u2f(0x33800000u), u2f(0x33800000u), u2f(0x33800000u) };
    float va[4] = { u2f(0x3f800001u), u2f(0x3f800001u), u2f(0x3f800001u), u2f(0x3f800001u) };
    float ga[4] = { u2f(0xbf666668u), u2f(0xbf666668u), u2f(0xbf666668u), u2f(0xbf666668u) };
    float wo[4], vo[4];
    as_if_momentum_sgd_neon_loop(wo, vo, wa, va, ga, 1, mu_w, lr_w);
    float v_fma = fmaf(mu_w, va[0], ga[0]);
    float w_fma = wa[0] - lr_w * v_fma;
    int fma_ok = (f2u(vo[0]) == 0x00000000u && f2u(wo[0]) == 0x33800000u &&
                  f2u(v_fma) == 0xb24cccd0u && f2u(w_fma) == 0x3399999au);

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
    as_if_momentum_sgd_neon_loop(w_out, v_out, w_in, v_in, g, N / 4, mu, lr);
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
        as_if_momentum_sgd_neon_loop(w_out, v_out, w_in, v_in, g, N / 4, mu, lr);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("momentum-sgd-neon: live_bytes=%zu/60 diffs=%d | fma_stat_refute=%s (unfused=%08x/%08x fma=%08x/%08x) | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, fma_ok ? "PASS" : "FAIL", f2u(vo[0]), f2u(wo[0]), f2u(v_fma), f2u(w_fma),
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !fma_ok || diffs) ? 1 : 0;
}
