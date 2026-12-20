#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_axpby_neon_loop(float *dst, const float *x, const float *y, size_t n_vec4, float alpha, float beta);
extern const uint8_t as_if_axpby_neon_loop_end[];

static const uint8_t EXP_BYTES[48] = {
    0x63, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x23, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c, 0x40, 0xdc, 0x20, 0x6e,
    0x61, 0xdc, 0x21, 0x6e, 0x00, 0xd4, 0x21, 0x4e, 0x00, 0x04, 0x81, 0x3c,
    0x63, 0x04, 0x00, 0xf1, 0x21, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_axpby_neon_loop;
    size_t fn_len = (size_t)(as_if_axpby_neon_loop_end - fn_start);
    int bdiff = (fn_len != 48);
    for (size_t i = 0; i < 48 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    float aw = u2f(0x3f800001u);
    float xa[4] = { aw, aw, aw, aw }, ya[4] = { -aw, -aw, -aw, -aw }, oa[4];
    as_if_axpby_neon_loop(oa, xa, ya, 1, aw, aw);
    float fma_v = fmaf(aw, aw, aw * (-aw));
    int fma_ok = (f2u(oa[0]) == 0x00000000u && f2u(fma_v) == 0x28800000u);

    enum { N = 2048 };
    float x[N], y[N], out[N], out_sw[N];
    float alpha = 0.75f, beta = -0.375f;
    uint32_t rng = 0x31313131u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        x[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        y[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
    }
    as_if_axpby_neon_loop(out, x, y, N / 4, alpha, beta);
    as_if_axpby_neon_loop(out_sw, y, x, N / 4, beta, alpha);
    int diffs = 0, sym_diffs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float ref = (alpha * x[i]) + (beta * y[i]);
        if (f2u(out[i]) != f2u(ref)) ++diffs;
        if (f2u(out[i]) != f2u(out_sw[i])) ++sym_diffs;
        hash ^= (uint64_t)f2u(out[i]); hash *= 1099511628211ULL;
    }

    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) as_if_axpby_neon_loop(out, x, y, N / 4, alpha, beta);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("axpby-neon: live_bytes=%zu/48 diffs=%d | fma_cancel_refute=%s (unfused=%08x fma=%08x) | sym_diffs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, fma_ok ? "PASS" : "FAIL", f2u(oa[0]), f2u(fma_v), sym_diffs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !fma_ok || sym_diffs || diffs) ? 1 : 0;
}
