#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_mse_sq_neon_loop(float *out, const float *pred, const float *target, size_t n_vec4);
extern const uint8_t as_if_mse_sq_neon_loop_end[];

static const uint8_t EXP_BYTES[36] = {
    0x03, 0x01, 0x00, 0xb4, 0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c,
    0x00, 0xd4, 0xa1, 0x4e, 0x00, 0xdc, 0x20, 0x6e, 0x00, 0x04, 0x81, 0x3c,
    0x63, 0x04, 0x00, 0xf1, 0x41, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_mse_sq_neon_loop;
    size_t fn_len = (size_t)(as_if_mse_sq_neon_loop_end - fn_start);
    int bdiff = (fn_len != 36);
    for (size_t i = 0; i < 36 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    float vw = u2f(0x3f800001u);
    float pa[4] = { vw, vw, vw, vw }, oa[4];
    as_if_mse_sq_neon_loop(oa, pa, pa, 1);
    float fma_exp = fmaf(vw, vw, fmaf((-2.0f * vw), vw, vw * vw));
    int fma_ok = (f2u(oa[0]) == 0x00000000u && f2u(fma_exp) == 0x28800000u);

    enum { N = 2048 };
    float pred[N], targ[N], out[N];
    uint32_t rng = 0x28282828u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        pred[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.5f;
        rng = rng * 1664525u + 1013904223u;
        targ[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.5f;
    }
    as_if_mse_sq_neon_loop(out, pred, targ, N / 4);
    int diffs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float d = pred[i] - targ[i];
        float ref = d * d;
        if (f2u(out[i]) != f2u(ref)) ++diffs;
        hash ^= (uint64_t)f2u(out[i]);
        hash *= 1099511628211ULL;
    }

    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) as_if_mse_sq_neon_loop(out, pred, targ, N / 4);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("mse-sq-neon: live_bytes=%zu/36 diffs=%d | fma_zero_loss_refute=%s (unfused=%08x fma=%08x) | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, fma_ok ? "PASS" : "FAIL", f2u(oa[0]), f2u(fma_exp),
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !fma_ok || diffs) ? 1 : 0;
}
