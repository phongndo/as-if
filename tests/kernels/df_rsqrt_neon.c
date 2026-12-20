#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_df_rsqrt_neon_loop(float *xh_io, float *xl_io, size_t n_vec4, float scale);
extern const uint8_t as_if_df_rsqrt_neon_loop_end[];

static const uint8_t EXPECTED[96] = {
    0x06, 0x04, 0x04, 0x4e, 0xc2, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x02, 0xf8, 0xa1, 0x6e, 0x43, 0xf8, 0xa0, 0x6e,
    0x60, 0xcc, 0x22, 0x4e, 0x00, 0xd4, 0x21, 0x4e, 0x43, 0xd4, 0x22, 0x4e,
    0x03, 0xfc, 0x23, 0x6e, 0xc5, 0xfc, 0x22, 0x6e, 0xa4, 0xf8, 0xa0, 0x6e,
    0xc0, 0x1c, 0xa6, 0x4e, 0x80, 0xcc, 0x22, 0x4e, 0x80, 0xcc, 0x23, 0x4e,
    0x03, 0xfc, 0x22, 0x6e, 0xa0, 0xd4, 0x23, 0x4e, 0x01, 0xd4, 0xa5, 0x4e,
    0x61, 0xd4, 0xa1, 0x4e, 0x00, 0x04, 0x81, 0x3c, 0x21, 0x04, 0x81, 0x3c,
    0x42, 0x04, 0x00, 0xf1, 0x81, 0xfd, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6,
};

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(void) {
    const uint8_t *live = (const uint8_t *)as_if_df_rsqrt_neon_loop;
    size_t len = (size_t)(as_if_df_rsqrt_neon_loop_end - live);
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

    as_if_df_rsqrt_neon_loop(xh, xl, N / 4, sc);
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
    for (int r = 0; r < REPS; ++r) as_if_df_rsqrt_neon_loop(xh, xl, N / 4, sc);
    double t1 = now_ns();
    printf("m5_df_rsqrt: diffs=%llu/%d witness_errs=%llu w0=(%08x,%08x) hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)werrs, w0h, w0l,
           (unsigned long long)h, (t1 - t0) / ((double)N * REPS));
    return (diffs || werrs) ? 1 : 0;
}
