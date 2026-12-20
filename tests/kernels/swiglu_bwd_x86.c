#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_swiglu_bwd16_avx512(
    float *dgate, float *dup,
    const float *dy, const float *gate, const float *up);
extern const uint8_t as_if_swiglu_bwd16_avx512_end[];

static const uint8_t EXP_BYTES[46] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x09,
    0x62, 0xd1, 0x7c, 0x48, 0x10, 0x10, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xd2,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc9, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x17,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e, 0xc5, 0xf8, 0x77, 0xc3
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_swiglu_bwd16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_swiglu_bwd16_avx512,
                                  (uintptr_t)as_if_swiglu_bwd16_avx512_end);
        return 1;
    }
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_swiglu_bwd16_avx512;
    size_t fn_len = (size_t)(as_if_swiglu_bwd16_avx512_end - fn_start);
    int bdiff = (fn_len != 46);
    for (size_t i = 0; i < 46 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    /* 1. Signed-zero gradient propagation witness */
    float dyz[16], gz[16], uz[16], dgz[16], duz[16];
    for (int i = 0; i < 16; ++i) {
        dyz[i] = u2f(0x00000000u);
        gz[i]  = u2f(0x3f800000u);
        uz[i]  = u2f(0xbf800000u);
    }
    as_if_swiglu_bwd16_avx512(dgz, duz, dyz, gz, uz);
    int sz_ok = (f2u(dgz[0]) == 0x80000000u && f2u(duz[0]) == 0x00000000u);

    /* 2. Canonical 2048-element differential test + swap duality + FNV-1a hash */
    enum { N = 2048 };
    float dy[N], gate[N], up[N], dgate[N], dup[N], dgate_sw[N], dup_sw[N];
    uint32_t rng = 0x30303030u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        dy[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.0f;
        rng = rng * 1664525u + 1013904223u;
        gate[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        up[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
    }
    for (int i = 0; i < N; i += 16) {
        as_if_swiglu_bwd16_avx512(dgate + i, dup + i, dy + i, gate + i, up + i);
        as_if_swiglu_bwd16_avx512(dgate_sw + i, dup_sw + i, dy + i, up + i, gate + i);
    }
    int diffs = 0, swap_diffs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float rdg = dy[i] * up[i];
        float rdu = dy[i] * gate[i];
        if (f2u(dgate[i]) != f2u(rdg) || f2u(dup[i]) != f2u(rdu)) ++diffs;
        if (f2u(dgate_sw[i]) != f2u(dup[i]) || f2u(dup_sw[i]) != f2u(dgate[i])) ++swap_diffs;
        hash ^= (uint64_t)f2u(dgate[i]); hash *= 1099511628211ULL;
        hash ^= (uint64_t)f2u(dup[i]);   hash *= 1099511628211ULL;
    }

    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it)
        for (int i = 0; i < N; i += 16)
            as_if_swiglu_bwd16_avx512(dgate + i, dup + i, dy + i, gate + i, up + i);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("swiglu-bwd-x86: live_bytes=%zu/46 diffs=%d | signed_zero=%s (dg=%08x du=%08x) | swap_diffs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, sz_ok ? "PASS" : "FAIL", f2u(dgz[0]), f2u(duz[0]), swap_diffs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !sz_ok || swap_diffs || diffs) ? 1 : 0;
}
