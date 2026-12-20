#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_eft_twosum_neon_loop(float *s_out, float *e_out, const float *a, const float *b, size_t n_vec4);
extern const uint8_t as_if_eft_twosum_neon_loop_end[];

static const uint8_t EXP_BYTES[56] = {
    0xa4, 0x01, 0x00, 0xb4, 0x40, 0x04, 0xc1, 0x3c,
    0x61, 0x04, 0xc1, 0x3c, 0x02, 0xd4, 0x21, 0x4e,
    0x43, 0xd4, 0xa0, 0x4e, 0x44, 0xd4, 0xa3, 0x4e,
    0x00, 0xd4, 0xa4, 0x4e, 0x21, 0xd4, 0xa3, 0x4e,
    0x00, 0xd4, 0x21, 0x4e, 0x02, 0x04, 0x81, 0x3c,
    0x20, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0xa1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_eft_twosum_neon_loop;
    size_t fn_len = (size_t)(as_if_eft_twosum_neon_loop_end - fn_start);
    int bdiff = (fn_len != 56);
    for (size_t i = 0; i < 56 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    float wa[4] = { u2f(0x3f800000u), u2f(0x3f800000u), u2f(0x3f800000u), u2f(0x3f800000u) };
    float wb[4] = { u2f(0x33800000u), u2f(0x33800000u), u2f(0x33800000u), u2f(0x33800000u) };
    float ws[4], we[4], ws2[4], we2[4];
    as_if_eft_twosum_neon_loop(ws, we, wa, wb, 1);
    as_if_eft_twosum_neon_loop(ws2, we2, wb, wa, 1);
    int witness_ok = (f2u(ws[0]) == 0x3f800000u && f2u(we[0]) == 0x33800000u &&
                      f2u(ws2[0]) == 0x3f800000u && f2u(we2[0]) == 0x33800000u);

    enum { N = 2048 };
    float a[N], b[N], s_out[N], e_out[N];
    uint32_t rng = 0x32323232u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        a[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 100.0f;
        rng = rng * 1664525u + 1013904223u;
        b[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 1e-4f;
    }
    as_if_eft_twosum_neon_loop(s_out, e_out, a, b, N / 4);
    int diffs = 0, exact_errs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        volatile float s = a[i] + b[i];
        volatile float bb = s - a[i];
        volatile float aa = s - bb;
        volatile float da = a[i] - aa;
        volatile float db = b[i] - bb;
        volatile float e = da + db;
        if (f2u(s_out[i]) != f2u(s) || f2u(e_out[i]) != f2u(e)) ++diffs;
        if ((double)s_out[i] + (double)e_out[i] != (double)a[i] + (double)b[i]) ++exact_errs;
        hash ^= (uint64_t)f2u(s_out[i]); hash *= 1099511628211ULL;
        hash ^= (uint64_t)f2u(e_out[i]); hash *= 1099511628211ULL;
    }

    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) as_if_eft_twosum_neon_loop(s_out, e_out, a, b, N / 4);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("eft-twosum-neon: live_bytes=%zu/56 diffs=%d | witness=%s (s=%08x e=%08x) | exact_R_errs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, witness_ok ? "PASS" : "FAIL", f2u(ws[0]), f2u(we[0]), exact_errs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !witness_ok || exact_errs || diffs) ? 1 : 0;
}
