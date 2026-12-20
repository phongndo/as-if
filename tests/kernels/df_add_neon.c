/* Live-pinned ARM64 NEON test & benchmark for Pillar #35 `as_if_df_add_neon_loop`. */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_df_add_neon_loop(float *sh_io, float *sl_io, const float *yh, const float *yl, size_t n_vec4);
extern const uint8_t as_if_df_add_neon_loop_end[];

static const uint8_t EXPECTED[84] = {
    0x84, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d, 0x21, 0x00, 0xc0, 0x3d,
    0x42, 0x04, 0xc1, 0x3c, 0x63, 0x04, 0xc1, 0x3c, 0x04, 0xd4, 0x22, 0x4e,
    0x85, 0xd4, 0xa0, 0x4e, 0x86, 0xd4, 0xa5, 0x4e, 0x00, 0xd4, 0xa6, 0x4e,
    0x42, 0xd4, 0xa5, 0x4e, 0x00, 0xd4, 0x22, 0x4e, 0x21, 0xd4, 0x23, 0x4e,
    0x00, 0xd4, 0x21, 0x4e, 0x81, 0xd4, 0x20, 0x4e, 0x22, 0xd4, 0xa4, 0x4e,
    0x00, 0xd4, 0xa2, 0x4e, 0x01, 0x04, 0x81, 0x3c, 0x20, 0x04, 0x81, 0x3c,
    0x84, 0x04, 0x00, 0xf1, 0xc1, 0xfd, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(void) {
    const uint8_t *p = (const uint8_t *)(uintptr_t)&as_if_df_add_neon_loop;
    size_t len = (size_t)(as_if_df_add_neon_loop_end - p);
    int bdiff = (len != sizeof(EXPECTED));
    for (size_t i = 0; i < sizeof(EXPECTED) && !bdiff; ++i) if (p[i] != EXPECTED[i]) bdiff++;
    printf("live_pin: len=%zu/%zu byte_diffs=%d\n", len, sizeof(EXPECTED), bdiff);
    if (bdiff) return 1;

    enum { N = 2048 };
    float xh[N], xl[N], yh[N], yl[N], xh0[N], xl0[N];
    uint32_t st = 0x243f6a88u;
    for (int i = 0; i < N; ++i) {
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; xh[i] = ((int32_t)st) * 0x1p-30f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; xl[i] = ((int32_t)st) * 0x1p-54f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; yh[i] = ((int32_t)st) * 0x1p-30f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5; yl[i] = ((int32_t)st) * 0x1p-54f;
    }
    xh[0] = u2f(0x3f800000u); xl[0] = u2f(0x29000000u); yh[0] = u2f(0x33800000u); yl[0] = 0.0f;
    memcpy(xh0, xh, sizeof(xh)); memcpy(xl0, xl, sizeof(xl));

    as_if_df_add_neon_loop(xh, xl, yh, yl, N / 4);
    uint64_t diffs = 0, werrs = 0, h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float s = xh0[i] + yh[i];
        float v = s - xh0[i];
        float xhp = s - v;
        float e = (xh0[i] - xhp) + (yh[i] - v);
        float t = e + (xl0[i] + yl[i]);
        float sh = s + t;
        float sl = t - (sh - s);
        if (f2u(xh[i]) != f2u(sh) || f2u(xl[i]) != f2u(sl)) diffs++;
        if (i == 0 && (f2u(xh[0]) != 0x3f800001u || f2u(xl[0]) != 0xb37ffff8u)) werrs++;
        h ^= f2u(xh[i]); h *= 1099511628211ULL;
        h ^= f2u(xl[i]); h *= 1099511628211ULL;
    }
    const int REPS = 20000;
    double t0 = now_ns();
    for (int r = 0; r < REPS; ++r) as_if_df_add_neon_loop(xh, xl, yh, yl, N / 4);
    double t1 = now_ns();
    printf("m5_df_add: diffs=%llu/%d witness_errs=%llu hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)werrs, (unsigned long long)h,
           (t1 - t0) / ((double)N * REPS));
    return (diffs || werrs) ? 1 : 0;
}
