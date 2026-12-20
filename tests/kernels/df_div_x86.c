#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "live.h"

#pragma STDC FP_CONTRACT OFF

extern void as_if_df_div16_avx512(float *xh_io, float *xl_io, const float *yh, const float *yl);
extern const uint8_t as_if_df_div16_avx512_end[];

static const uint8_t EXPECTED[88] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x5e, 0xe2, 0x62, 0xf2, 0x5d, 0x48, 0xbc, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf2, 0x5d, 0x48, 0xbc, 0xc3,
    0x62, 0xf1, 0x7c, 0x48, 0x5e, 0xea, 0x62, 0xf1, 0x5c, 0x48, 0x58, 0xc5,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xcc, 0x62, 0xf1, 0x54, 0x48, 0x5c, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e,
    0xc5, 0xf8, 0x77, 0xc3,
};

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_df_div16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_df_div16_avx512, (uintptr_t)as_if_df_div16_avx512_end);
        return 1;
    }
    const uint8_t *live = (const uint8_t *)as_if_df_div16_avx512;
    size_t len = (size_t)(as_if_df_div16_avx512_end - live);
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
        st ^= st << 13; st ^= st >> 17; st ^= st << 5;
        float yv = ((int32_t)st) * 0x1p-30f;
        yh[i] = (fabsf(yv) < 0.25f) ? (yv < 0.0f ? -1.5f : 1.5f) : yv;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; yl[i] = ((int32_t)st) * 0x1p-54f;
    }
    /* Adversarial 48-bit witness in lane 0: (1.0f, 0.0f) / (3.0f, 0.0f) */
    xh[0] = 1.0f; xl[0] = 0.0f; yh[0] = 3.0f; yl[0] = 0.0f;
    memcpy(xh0, xh, sizeof(xh)); memcpy(xl0, xl, sizeof(xl));

    for (int i = 0; i < N; i += 16) as_if_df_div16_avx512(xh + i, xl + i, yh + i, yl + i);
    uint64_t diffs = 0, werrs = 0, h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float q1 = xh0[i] / yh[i];
        float r0 = fmaf(-q1, yh[i], xh0[i]);
        float r1 = r0 + xl0[i];
        float r2 = fmaf(-q1, yl[i], r1);
        float q2 = r2 / yh[i];
        float qh = q1 + q2;
        float ql = q2 - (qh - q1);
        if (f2u(xh[i]) != f2u(qh) || f2u(xl[i]) != f2u(ql)) diffs++;
        if (i == 0 && (f2u(xh[0]) != 0x3eaaaaabu || f2u(xl[0]) != 0xb22aaaabu)) werrs++;
        h ^= f2u(xh[i]); h *= 1099511628211ULL;
        h ^= f2u(xl[i]); h *= 1099511628211ULL;
    }
    const int REPS = 20000;
    double t0 = now_ns();
    for (int r = 0; r < REPS; ++r)
        for (int i = 0; i < N; i += 16) as_if_df_div16_avx512(xh + i, xl + i, yh + i, yl + i);
    double t1 = now_ns();
    printf("zen5_df_div: diffs=%llu/%d witness_errs=%llu hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)werrs, (unsigned long long)h,
           (t1 - t0) / ((double)N * REPS));
    return (diffs || werrs) ? 1 : 0;
}
