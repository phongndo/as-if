#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_swiglu_bwd_neon_loop(
    float *dgate, float *dup,
    const float *dy, const float *gate, const float *up,
    size_t n_vec4);
extern const uint8_t as_if_swiglu_bwd_neon_loop_end[];

static const uint8_t EXP_BYTES[44] = {
    0x45, 0x01, 0x00, 0xb4, 0x40, 0x04, 0xc1, 0x3c, 0x61, 0x04, 0xc1, 0x3c,
    0x82, 0x04, 0xc1, 0x3c, 0x02, 0xdc, 0x22, 0x6e, 0x01, 0xdc, 0x21, 0x6e,
    0x02, 0x04, 0x81, 0x3c, 0x21, 0x04, 0x81, 0x3c, 0xa5, 0x04, 0x00, 0xf1,
    0x01, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_swiglu_bwd_neon_loop;
    size_t fn_len = (size_t)(as_if_swiglu_bwd_neon_loop_end - fn_start);
    int bdiff = (fn_len != 44);
    for (size_t i = 0; i < 44 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    float dyz[4] = { u2f(0x00000000u), 0, 0, 0 };
    float gz[4]  = { u2f(0x3f800000u), 0, 0, 0 };
    float uz[4]  = { u2f(0xbf800000u), 0, 0, 0 };
    float dgz[4], duz[4];
    as_if_swiglu_bwd_neon_loop(dgz, duz, dyz, gz, uz, 1);
    int sz_ok = (f2u(dgz[0]) == 0x80000000u && f2u(duz[0]) == 0x00000000u);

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
    as_if_swiglu_bwd_neon_loop(dgate, dup, dy, gate, up, N / 4);
    as_if_swiglu_bwd_neon_loop(dgate_sw, dup_sw, dy, up, gate, N / 4);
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
        as_if_swiglu_bwd_neon_loop(dgate, dup, dy, gate, up, N / 4);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("swiglu-bwd-neon: live_bytes=%zu/44 diffs=%d | signed_zero=%s (dg=%08x du=%08x) | swap_diffs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, sz_ok ? "PASS" : "FAIL", f2u(dgz[0]), f2u(duz[0]), swap_diffs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !sz_ok || swap_diffs || diffs) ? 1 : 0;
}
