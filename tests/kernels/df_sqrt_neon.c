#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_df_sqrt_neon_loop(float *xh_io, float *xl_io, size_t n_vec4);
extern const uint8_t as_if_df_sqrt_neon_loop_end[];

static const uint8_t EXPECTED[68] = {
    0x02, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d, 0x21, 0x00, 0xc0, 0x3d,
    0x02, 0xf8, 0xa1, 0x6e, 0x43, 0xf8, 0xa0, 0x6e, 0x60, 0xcc, 0x22, 0x4e,
    0x00, 0xd4, 0x21, 0x4e, 0x43, 0xd4, 0x22, 0x4e, 0x03, 0xfc, 0x23, 0x6e,
    0x40, 0xd4, 0x23, 0x4e, 0x01, 0xd4, 0xa2, 0x4e, 0x61, 0xd4, 0xa1, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x21, 0x04, 0x81, 0x3c, 0x42, 0x04, 0x00, 0xf1,
    0x41, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6,
};

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(void) {
    const uint8_t *live = (const uint8_t *)as_if_df_sqrt_neon_loop;
    size_t len = (size_t)(as_if_df_sqrt_neon_loop_end - live);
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

    as_if_df_sqrt_neon_loop(xh, xl, N / 4);
    uint64_t diffs = 0, werrs = 0, h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float y0 = sqrtf(xh0[i]);
        float r0 = fmaf(-y0, y0, xh0[i]);
        float r1 = r0 + xl0[i];
        float d  = y0 + y0;
        float y1 = r1 / d;
        float sh = y0 + y1;
        float sl = y1 - (sh - y0);
        if (f2u(xh[i]) != f2u(sh) || f2u(xl[i]) != f2u(sl)) diffs++;
        if (i == 0 && (f2u(xh[0]) != 0x3fb504f3u || f2u(xl[0]) == 0u)) werrs++;
        h ^= f2u(xh[i]); h *= 1099511628211ULL;
        h ^= f2u(xl[i]); h *= 1099511628211ULL;
    }
    const int REPS = 20000;
    double t0 = now_ns();
    for (int r = 0; r < REPS; ++r) as_if_df_sqrt_neon_loop(xh, xl, N / 4);
    double t1 = now_ns();
    printf("m5_df_sqrt: diffs=%llu/%d witness_errs=%llu w0=(%08x,%08x) hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)werrs, f2u(xh[0]), f2u(xl[0]),
           (unsigned long long)h, (t1 - t0) / ((double)N * REPS));
    return (diffs || werrs) ? 1 : 0;
}
