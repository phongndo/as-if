#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_axpby16_avx512(float *dst, const float *x, const float *y, float alpha, float beta);
extern const uint8_t as_if_axpby16_avx512_end[];

static const uint8_t EXP_BYTES[52] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_axpby16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_axpby16_avx512,
                                  (uintptr_t)as_if_axpby16_avx512_end);
        return 1;
    }
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_axpby16_avx512;
    size_t fn_len = (size_t)(as_if_axpby16_avx512_end - fn_start);
    int bdiff = (fn_len != 52);
    for (size_t i = 0; i < 52 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    /* 1. FMA cancellation-breakdown refutation */
    float aw = u2f(0x3f800001u);
    float xa[16], ya[16], oa[16];
    for (int i = 0; i < 16; ++i) { xa[i] = aw; ya[i] = -aw; }
    as_if_axpby16_avx512(oa, xa, ya, aw, aw);
    float fma_v = fmaf(aw, aw, aw * (-aw));
    int fma_ok = (f2u(oa[0]) == 0x00000000u && f2u(fma_v) == 0x28800000u);

    /* 2. Canonical 2048-element differential test + swap symmetry + FNV-1a hash */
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
    for (int i = 0; i < N; i += 16) {
        as_if_axpby16_avx512(out + i, x + i, y + i, alpha, beta);
        as_if_axpby16_avx512(out_sw + i, y + i, x + i, beta, alpha);
    }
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
    for (int it = 0; it < ITERS; ++it)
        for (int i = 0; i < N; i += 16) as_if_axpby16_avx512(out + i, x + i, y + i, alpha, beta);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("axpby-x86: live_bytes=%zu/52 diffs=%d | fma_cancel_refute=%s (unfused=%08x fma=%08x) | sym_diffs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, fma_ok ? "PASS" : "FAIL", f2u(oa[0]), f2u(fma_v), sym_diffs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !fma_ok || sym_diffs || diffs) ? 1 : 0;
}
