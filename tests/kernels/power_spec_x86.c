#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_power_spec16_avx512(float *out, const float *re, const float *im);
extern const uint8_t as_if_power_spec16_avx512_end[];

static const uint8_t EXP_BYTES[40] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xc9,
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
        if (strcmp(argv[2], "as_if_power_spec16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_power_spec16_avx512,
                                  (uintptr_t)as_if_power_spec16_avx512_end);
        return 1;
    }
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_power_spec16_avx512;
    size_t fn_len = (size_t)(as_if_power_spec16_avx512_end - fn_start);
    int bdiff = (fn_len != 40);
    for (size_t i = 0; i < 40 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    /* 1. FMA 90-degree rotation / swap symmetry refutation */
    float re_w = u2f(0x3f800b52u), im_w = u2f(0x3f800000u);
    float re_a[16], im_a[16], out_a[16], out_b[16];
    for (int i = 0; i < 16; ++i) { re_a[i] = re_w; im_a[i] = im_w; }
    as_if_power_spec16_avx512(out_a, re_a, im_a);
    as_if_power_spec16_avx512(out_b, im_a, re_a);
    float fma1 = fmaf(re_w, re_w, im_w * im_w);
    float fma2 = fmaf(im_w, im_w, re_w * re_w);
    int fma_ok = (f2u(out_a[0]) == 0x40000b52u && f2u(out_b[0]) == 0x40000b52u &&
                  f2u(fma1) == 0x40000b53u && f2u(fma2) == 0x40000b52u);

    /* 2. Canonical 2048-element differential test + FNV-1a hash */
    enum { N = 2048 };
    float re[N], im[N], out[N];
    uint32_t rng = 0x27272727u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        re[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.5f;
        rng = rng * 1664525u + 1013904223u;
        im[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.5f;
    }
    for (int i = 0; i < N; i += 16) as_if_power_spec16_avx512(out + i, re + i, im + i);
    int diffs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float ref = (re[i] * re[i]) + (im[i] * im[i]);
        if (f2u(out[i]) != f2u(ref)) ++diffs;
        hash ^= (uint64_t)f2u(out[i]);
        hash *= 1099511628211ULL;
    }

    /* 3. Throughput benchmark */
    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it)
        for (int i = 0; i < N; i += 16) as_if_power_spec16_avx512(out + i, re + i, im + i);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("power-spec-x86: live_bytes=%zu/40 diffs=%d | fma_swap_refute=%s (unfused=%08x/%08x fma=%08x/%08x) | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, fma_ok ? "PASS" : "FAIL",
           f2u(out_a[0]), f2u(out_b[0]), f2u(fma1), f2u(fma2),
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !fma_ok || diffs) ? 1 : 0;
}
