/* Live-pinned ARM64 NEON test & benchmark for Pillar #34 `as_if_eft_comp_fma_neon_loop`. */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_eft_comp_fma_neon_loop(float *s_io, float *c_io, const float *a, const float *b, size_t n_vec4);
extern const uint8_t as_if_eft_comp_fma_neon_loop_end[];

static const uint8_t EXPECTED[84] = {
    0x84, 0x02, 0x00, 0xb4, 0x40, 0x04, 0xc1, 0x3c, 0x61, 0x04, 0xc1, 0x3c,
    0x02, 0x00, 0xc0, 0x3d, 0x23, 0x00, 0xc0, 0x3d, 0x04, 0xdc, 0x21, 0x6e,
    0x85, 0xf8, 0xa0, 0x6e, 0x05, 0xcc, 0x21, 0x4e, 0x40, 0xd4, 0x24, 0x4e,
    0x01, 0xd4, 0xa2, 0x4e, 0x06, 0xd4, 0xa1, 0x4e, 0x42, 0xd4, 0xa6, 0x4e,
    0x84, 0xd4, 0xa1, 0x4e, 0x42, 0xd4, 0x24, 0x4e, 0xa5, 0xd4, 0x22, 0x4e,
    0x63, 0xd4, 0x25, 0x4e, 0x00, 0x04, 0x81, 0x3c, 0x23, 0x04, 0x81, 0x3c,
    0x84, 0x04, 0x00, 0xf1, 0xc1, 0xfd, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(void) {
    const uint8_t *p = (const uint8_t *)(uintptr_t)&as_if_eft_comp_fma_neon_loop;
    size_t len = (size_t)(as_if_eft_comp_fma_neon_loop_end - p);
    int bdiff = (len != sizeof(EXPECTED));
    for (size_t i = 0; i < sizeof(EXPECTED) && !bdiff; ++i) if (p[i] != EXPECTED[i]) bdiff++;
    printf("live_pin: len=%zu/%zu byte_diffs=%d\n", len, sizeof(EXPECTED), bdiff);
    if (bdiff) return 1;

    enum { N = 2048 };
    float s[N], c[N], a[N], b[N], sref[N], cref[N];
    uint32_t st = 0x9e3779b9u;
    for (int i = 0; i < N; ++i) {
        st ^= st << 13; st ^= st >> 17; st ^= st << 5;
        s[i] = ((int32_t)st) * 0x1p-30f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5;
        c[i] = ((int32_t)st) * 0x1p-52f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5;
        a[i] = ((int32_t)st) * 0x1p-30f;
        st ^= st << 13; st ^= st >> 17; st ^= st << 5;
        b[i] = ((int32_t)st) * 0x1p-30f;
    }
    s[0] = 1.0f; c[0] = 0.0f; a[0] = u2f(0x3f800001u); b[0] = u2f(0x3f800001u);
    memcpy(sref, s, sizeof(s)); memcpy(cref, c, sizeof(c));

    as_if_eft_comp_fma_neon_loop(s, c, a, b, N / 4);
    uint64_t diffs = 0, exact_errs = 0, h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float pr = a[i] * b[i];
        float pi = fmaf(a[i], b[i], -pr);
        float hh = sref[i] + pr;
        float vv = hh - sref[i];
        float ss = hh - vv;
        float ds = sref[i] - ss;
        float dp = pr - vv;
        float sig = ds + dp;
        float cr = cref[i] + (pi + sig);
        if (f2u(s[i]) != f2u(hh) || f2u(c[i]) != f2u(cr)) diffs++;
        if (i == 0 && (f2u(s[0]) != 0x40000001u || f2u(c[0]) != 0x28800000u)) exact_errs++;
        h ^= f2u(s[i]); h *= 1099511628211ULL;
        h ^= f2u(c[i]); h *= 1099511628211ULL;
    }
    const int REPS = 20000;
    double t0 = now_ns();
    for (int r = 0; r < REPS; ++r) as_if_eft_comp_fma_neon_loop(s, c, a, b, N / 4);
    double t1 = now_ns();
    printf("m5_eft_comp_fma: diffs=%llu/%d witness_errs=%llu hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)exact_errs, (unsigned long long)h,
           (t1 - t0) / ((double)N * REPS));
    return (diffs || exact_errs) ? 1 : 0;
}
