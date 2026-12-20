#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_eft_twosum16_avx512(float *s_out, float *e_out, const float *a, const float *b);
extern const uint8_t as_if_eft_twosum16_avx512_end[];

static const uint8_t EXP_BYTES[64] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x09, 0x62, 0xf1, 0x7c, 0x48,
    0x58, 0xd1, 0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd8,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xe3, 0x62, 0xf1,
    0x7c, 0x48, 0x5c, 0xc4, 0x62, 0xf1, 0x74, 0x48,
    0x5c, 0xcb, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x17, 0x62, 0xf1,
    0x7c, 0x48, 0x11, 0x06, 0xc5, 0xf8, 0x77, 0xc3
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_eft_twosum16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_eft_twosum16_avx512,
                                  (uintptr_t)as_if_eft_twosum16_avx512_end);
        return 1;
    }
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_eft_twosum16_avx512;
    size_t fn_len = (size_t)(as_if_eft_twosum16_avx512_end - fn_start);
    int bdiff = (fn_len != 64);
    for (size_t i = 0; i < 64 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    /* 1. Knuth TwoSum witness (1.0f + 2^-24) & swap invariance */
    float wa[16], wb[16], ws[16], we[16], ws2[16], we2[16];
    for (int i = 0; i < 16; ++i) { wa[i] = u2f(0x3f800000u); wb[i] = u2f(0x33800000u); }
    as_if_eft_twosum16_avx512(ws, we, wa, wb);
    as_if_eft_twosum16_avx512(ws2, we2, wb, wa);
    int witness_ok = (f2u(ws[0]) == 0x3f800000u && f2u(we[0]) == 0x33800000u &&
                      f2u(ws2[0]) == 0x3f800000u && f2u(we2[0]) == 0x33800000u);

    /* 2. Canonical 2048-element differential test + exact double-precision sum check + FNV-1a hash */
    enum { N = 2048 };
    float a[N], b[N], s_out[N], e_out[N];
    uint32_t rng = 0x32323232u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        a[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 100.0f;
        rng = rng * 1664525u + 1013904223u;
        b[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 1e-4f;
    }
    for (int i = 0; i < N; i += 16) as_if_eft_twosum16_avx512(s_out + i, e_out + i, a + i, b + i);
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
    for (int it = 0; it < ITERS; ++it)
        for (int i = 0; i < N; i += 16) as_if_eft_twosum16_avx512(s_out + i, e_out + i, a + i, b + i);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("eft-twosum-x86: live_bytes=%zu/64 diffs=%d | witness=%s (s=%08x e=%08x) | exact_R_errs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, witness_ok ? "PASS" : "FAIL", f2u(ws[0]), f2u(we[0]), exact_errs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !witness_ok || exact_errs || diffs) ? 1 : 0;
}
