#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_eft_twoprod_neon_loop(float *p_out, float *e_out, const float *a, const float *b, size_t n_vec4);
extern const uint8_t as_if_eft_twoprod_neon_loop_end[];

static const uint8_t EXP_BYTES[44] = {
    0x44, 0x01, 0x00, 0xb4, 0x40, 0x04, 0xc1, 0x3c,
    0x61, 0x04, 0xc1, 0x3c, 0x02, 0xdc, 0x21, 0x6e,
    0x43, 0xf8, 0xa0, 0x6e, 0x03, 0xcc, 0x21, 0x4e,
    0x02, 0x04, 0x81, 0x3c, 0x23, 0x04, 0x81, 0x3c,
    0x84, 0x04, 0x00, 0xf1, 0x01, 0xff, 0xff, 0x54,
    0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_eft_twoprod_neon_loop;
    size_t fn_len = (size_t)(as_if_eft_twoprod_neon_loop_end - fn_start);
    int bdiff = (fn_len != 44);
    for (size_t i = 0; i < 44 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    float wa[4] = { u2f(0x3f800001u), u2f(0x3f800001u), u2f(0x3f800001u), u2f(0x3f800001u) };
    float wp[4], we[4];
    as_if_eft_twoprod_neon_loop(wp, we, wa, wa, 1);
    int witness_ok = (f2u(wp[0]) == 0x3f800002u && f2u(we[0]) == 0x28800000u);

    enum { N = 2048 };
    float a[N], b[N], p_out[N], e_out[N];
    uint32_t rng = 0x33333333u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        a[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 7.0f;
        rng = rng * 1664525u + 1013904223u;
        b[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 7.0f;
    }
    as_if_eft_twoprod_neon_loop(p_out, e_out, a, b, N / 4);
    int diffs = 0, exact_errs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float p = a[i] * b[i];
        float e = fmaf(a[i], b[i], -p);
        if (f2u(p_out[i]) != f2u(p) || f2u(e_out[i]) != f2u(e)) ++diffs;
        if ((double)p_out[i] + (double)e_out[i] != (double)a[i] * (double)b[i]) ++exact_errs;
        hash ^= (uint64_t)f2u(p_out[i]); hash *= 1099511628211ULL;
        hash ^= (uint64_t)f2u(e_out[i]); hash *= 1099511628211ULL;
    }

    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) as_if_eft_twoprod_neon_loop(p_out, e_out, a, b, N / 4);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("eft-twoprod-neon: live_bytes=%zu/44 diffs=%d | witness=%s (p=%08x e=%08x) | exact_R_errs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, witness_ok ? "PASS" : "FAIL", f2u(wp[0]), f2u(we[0]), exact_errs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !witness_ok || exact_errs || diffs) ? 1 : 0;
}
