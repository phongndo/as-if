/* Live-pinned x86-64 AVX-512F test & benchmark for Pillar #34 `as_if_eft_comp_fma16_avx512`. */
#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_eft_comp_fma16_avx512(float *s_io, float *c_io, const float *a, const float *b);
extern const uint8_t as_if_eft_comp_fma16_avx512_end[];

static const uint8_t EXPECTED[106] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x09,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x17, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x1e,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe1, 0x62, 0xf1, 0x7c, 0x48, 0x28, 0xec,
    0x62, 0xf2, 0x7d, 0x48, 0xba, 0xe9, 0x62, 0xf1, 0x6c, 0x48, 0x58, 0xc4,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xca, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xf1,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd6, 0x62, 0xf1, 0x5c, 0x48, 0x5c, 0xe1,
    0x62, 0xf1, 0x6c, 0x48, 0x58, 0xd4, 0x62, 0xf1, 0x54, 0x48, 0x58, 0xea,
    0x62, 0xf1, 0x64, 0x48, 0x58, 0xdd, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x1e, 0xc5, 0xf8, 0x77, 0xc3
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static double now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec; }

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_eft_comp_fma16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_eft_comp_fma16_avx512,
                                  (uintptr_t)as_if_eft_comp_fma16_avx512_end);
        return 1;
    }
    const uint8_t *p = (const uint8_t *)(uintptr_t)&as_if_eft_comp_fma16_avx512;
    size_t len = (size_t)(as_if_eft_comp_fma16_avx512_end - p);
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
    /* Adversarial exact-tail witness in lane 0: s=1, c=0, a=b=1+2^-23 */
    s[0] = 1.0f; c[0] = 0.0f; a[0] = u2f(0x3f800001u); b[0] = u2f(0x3f800001u);
    memcpy(sref, s, sizeof(s)); memcpy(cref, c, sizeof(c));

    for (int i = 0; i < N; i += 16) as_if_eft_comp_fma16_avx512(s + i, c + i, a + i, b + i);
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
        /* Check exact residual vs double when c_in=0 in lane 0 */
        if (i == 0 && (f2u(s[0]) != 0x40000001u || f2u(c[0]) != 0x28800000u)) exact_errs++;
        h ^= f2u(s[i]); h *= 1099511628211ULL;
        h ^= f2u(c[i]); h *= 1099511628211ULL;
    }
    const int REPS = 20000;
    double t0 = now_ns();
    for (int r = 0; r < REPS; ++r)
        for (int i = 0; i < N; i += 16) as_if_eft_comp_fma16_avx512(s + i, c + i, a + i, b + i);
    double t1 = now_ns();
    printf("zen5_eft_comp_fma: diffs=%llu/%d witness_errs=%llu hash=%016llx ns_per_el=%.4f\n",
           (unsigned long long)diffs, N, (unsigned long long)exact_errs, (unsigned long long)h,
           (t1 - t0) / ((double)N * REPS));
    return (diffs || exact_errs) ? 1 : 0;
}
