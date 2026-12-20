#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "live.h"

#pragma STDC FP_CONTRACT OFF

extern void as_if_df_rsqrt16_avx512(float *xh_io, float *xl_io, float scale);
extern const uint8_t as_if_df_rsqrt16_avx512_end[];

static const uint8_t EXPECTED[106] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48, 0x51, 0xd0,
    0x62, 0xf2, 0x6d, 0x48, 0xbc, 0xc2, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x6c, 0x48, 0x58, 0xda, 0x62, 0xf1, 0x7c, 0x48, 0x5e, 0xdb,
    0x62, 0xf1, 0x5c, 0x48, 0x5e, 0xea, 0x62, 0xf2, 0x55, 0x48, 0xbc, 0xe2,
    0x62, 0xf2, 0x55, 0x48, 0xbc, 0xe3, 0x62, 0xf1, 0x5c, 0x48, 0x5e, 0xda,
    0x62, 0xf1, 0x54, 0x48, 0x58, 0xc3, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xcd,
    0x62, 0xf1, 0x64, 0x48, 0x5c, 0xc9, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e, 0xc5, 0xf8, 0x77, 0xc3,
};

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_df_rsqrt16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_df_rsqrt16_avx512, (uintptr_t)as_if_df_rsqrt16_avx512_end);
        return 1;
    }
    const uint8_t *live = (const uint8_t *)as_if_df_rsqrt16_avx512;
    size_t len = (size_t)(as_if_df_rsqrt16_avx512_end - live);
    size_t bdiffs = (len != sizeof(EXPECTED)) ? sizeof(EXPECTED) : 0;
    if (!bdiffs) for (size_t i = 0; i < len; ++i) if (live[i] != EXPECTED[i]) bdiffs++;
    printf("live_pin: len=%zu/%zu byte_diffs=%zu\n", len, sizeof(EXPECTED), bdiffs);
    if (bdiffs) return 1;

    enum { N = 2048 };
    float xh[N], xl[N], xh0[N], xl0[N];
    uint32_t st = 0x243f6a88u;
    for (int i = 0; i < N; ++i) {
        st ^= st << 13; st ^= st >> 17; st ^= st << 5;
        xh[i] = 0.25f + (float)(st & 0x7fffffffu) * 0x1p-28f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5;
        xl[i] = ((int32_t)st) * 0x1p-54f;
    }
    xh[0] = 2.0f; xl[0] = 0.0f;
    memcpy(xh0, xh, sizeof(xh)); memcpy(xl0, xl, sizeof(xl));
    const float sc = 1.0f;

    for (int i = 0; i < N; i += 16) as_if_df_rsqrt16_avx512(xh + i, xl + i, sc);
    uint32_t w0h = f2u(xh[0]), w0l = f2u(xl[0]);
    uint64_t diffs = 0, werrs = 0, h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float s0 = sqrtf(xh0[i]);
        float r0 = fmaf(-s0, s0, xh0[i]);
        float r1 = r0 + xl0[i];
        float d  = s0 + s0;
        float s1 = r1 / d;
        float q1 = sc / s0;
        float t0 = fmaf(-q1, s0, sc);
        float t1 = fmaf(-q1, s1, t0);
        float q2 = t1 / s0;
        float rh = q1 + q2;
        float rl = q2 - (rh - q1);
        if (f2u(xh[i]) != f2u(rh) || f2u(xl[i]) != f2u(rl)) diffs++;
        if (i == 0 && (w0h != 0x3f3504f3u || w0l == 0u)) werrs++;
        h ^= f2u(xh[i]); h *= 1099511628211ULL;
        h ^= f2u(xl[i]); h *= 1099511628211ULL;
    }
    const int REPS = 20000;
    double t0 = now_ns();
    for (int r = 0; r < REPS; ++r)
        for (int i = 0; i < N; i += 16) as_if_df_rsqrt16_avx512(xh + i, xl + i, sc);
    double t1 = now_ns();
    printf("zen5_df_rsqrt: diffs=%llu/%d witness_errs=%llu w0=(%08x,%08x) hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)werrs, w0h, w0l,
           (unsigned long long)h, (t1 - t0) / ((double)N * REPS));
    return (diffs || werrs) ? 1 : 0;
}
