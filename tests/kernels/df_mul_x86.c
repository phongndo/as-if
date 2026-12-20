#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "live.h"

#pragma STDC FP_CONTRACT OFF

extern void as_if_df_mul16_avx512(float *ph_io, float *pl_io, const float *yh, const float *yl);
extern const uint8_t as_if_df_mul16_avx512_end[];

static const uint8_t EXPECTED[88] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe2, 0x62, 0xf1, 0x7c, 0x48, 0x28, 0xec,
    0x62, 0xf2, 0x7d, 0x48, 0xba, 0xea, 0x62, 0xf2, 0x7d, 0x48, 0xb8, 0xeb,
    0x62, 0xf2, 0x75, 0x48, 0xb8, 0xea, 0x62, 0xf1, 0x5c, 0x48, 0x58, 0xc5,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xcc, 0x62, 0xf1, 0x54, 0x48, 0x5c, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e,
    0xc5, 0xf8, 0x77, 0xc3,
};

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_df_mul16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_df_mul16_avx512, (uintptr_t)as_if_df_mul16_avx512_end);
        return 1;
    }
    const uint8_t *live = (const uint8_t *)as_if_df_mul16_avx512;
    size_t len = (size_t)(as_if_df_mul16_avx512_end - live);
    size_t bdiffs = (len != sizeof(EXPECTED)) ? sizeof(EXPECTED) : 0;
    if (!bdiffs) for (size_t i = 0; i < len; ++i) if (live[i] != EXPECTED[i]) bdiffs++;
    printf("live_pin: len=%zu/%zu byte_diffs=%zu\n", len, sizeof(EXPECTED), bdiffs);
    if (bdiffs) return 1;

    enum { N = 2048 };
    float xh[N], xl[N], yh[N], yl[N], xh0[N], xl0[N];
    uint32_t st = 0x243f6a88u;
    for (int i = 0; i < N; ++i) {
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; xh[i] = ((int32_t)st) * 0x1p-30f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; xl[i] = ((int32_t)st) * 0x1p-54f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; yh[i] = ((int32_t)st) * 0x1p-30f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; yl[i] = ((int32_t)st) * 0x1p-54f;
    }
    /* Adversarial 48-bit witness in lane 0: (1 + 2^-23, 2^-45) * (1 + 2^-23, 0) */
    xh[0] = u2f(0x3f800001u); xl[0] = u2f(0x29000000u); yh[0] = u2f(0x3f800001u); yl[0] = 0.0f;
    memcpy(xh0, xh, sizeof(xh)); memcpy(xl0, xl, sizeof(xl));

    for (int i = 0; i < N; i += 16) as_if_df_mul16_avx512(xh + i, xl + i, yh + i, yl + i);
    uint64_t diffs = 0, werrs = 0, h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float p  = xh0[i] * yh[i];
        float e0 = fmaf(xh0[i], yh[i], -p);
        float e1 = fmaf(xh0[i], yl[i], e0);
        float e2 = fmaf(xl0[i], yh[i], e1);
        float ph = p + e2;
        float pl = e2 - (ph - p);
        if (f2u(xh[i]) != f2u(ph) || f2u(xl[i]) != f2u(pl)) diffs++;
        if (i == 0 && (f2u(xh[0]) != 0x3f800002u || f2u(xl[0]) != 0x29400001u)) werrs++;
        h ^= f2u(xh[i]); h *= 1099511628211ULL;
        h ^= f2u(xl[i]); h *= 1099511628211ULL;
    }
    const int REPS = 20000;
    double t0 = now_ns();
    for (int r = 0; r < REPS; ++r)
        for (int i = 0; i < N; i += 16) as_if_df_mul16_avx512(xh + i, xl + i, yh + i, yl + i);
    double t1 = now_ns();
    printf("zen5_df_mul: diffs=%llu/%d witness_errs=%llu hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)werrs, (unsigned long long)h,
           (t1 - t0) / ((double)N * REPS));
    return (diffs || werrs) ? 1 : 0;
}
