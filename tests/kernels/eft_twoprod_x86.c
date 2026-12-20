#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_eft_twoprod16_avx512(float *p_out, float *e_out, const float *a, const float *b);
extern const uint8_t as_if_eft_twoprod16_avx512_end[];

static const uint8_t EXP_BYTES[46] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x09, 0x62, 0xf1, 0x7c, 0x48,
    0x59, 0xd1, 0x62, 0xf1, 0x7c, 0x48, 0x28, 0xda,
    0x62, 0xf2, 0x7d, 0x48, 0xba, 0xd9, 0x62, 0xf1,
    0x7c, 0x48, 0x11, 0x17, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x1e, 0xc5, 0xf8, 0x77, 0xc3
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_eft_twoprod16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_eft_twoprod16_avx512,
                                  (uintptr_t)as_if_eft_twoprod16_avx512_end);
        return 1;
    }
    const uint8_t *fn_start = (const uint8_t *)(uintptr_t)&as_if_eft_twoprod16_avx512;
    size_t fn_len = (size_t)(as_if_eft_twoprod16_avx512_end - fn_start);
    int bdiff = (fn_len != 46);
    for (size_t i = 0; i < 46 && i < fn_len; ++i) if (fn_start[i] != EXP_BYTES[i]) ++bdiff;

    float wa[16], wp[16], we[16];
    for (int i = 0; i < 16; ++i) wa[i] = u2f(0x3f800001u);
    as_if_eft_twoprod16_avx512(wp, we, wa, wa);
    int witness_ok = (f2u(wp[0]) == 0x3f800002u && f2u(we[0]) == 0x28800000u);

    enum { N = 2048 };
    float a[N], b[N], p_out[N], e_out[N];
    uint32_t rng = 0x33333333u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        a[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 7.0f;
        rng = rng * 1664525u + 1013904223u;
        b[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 7.0f;
    }
    for (int i = 0; i < N; i += 16) as_if_eft_twoprod16_avx512(p_out + i, e_out + i, a + i, b + i);
    int diffs = 0, exact_errs = 0;
    uint64_t hash = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float p = a[i] * b[i];
        float e = fmaf(a[i], b[i], -p);
        if (f2u(p_out[i]) != f2u(p) || f2u(e_out[i]) != f2u(e)) ++diffs;
        if ((double)p_out[i] + (double)e_out[i] != (double)a[i] * (double)b[i]) ++exact_errs;
        hash ^= (uint64_t)f2u(p_out[i]); hash *= 1099511628211ULL;
        hash ^= (uint64_t)f2u(e_out[i]); hash *= 1099511628211ULL;
    }

    enum { ITERS = 50000 };
    uint64_t t0 = now_ns();
    for (int it = 0; it < ITERS; ++it)
        for (int i = 0; i < N; i += 16) as_if_eft_twoprod16_avx512(p_out + i, e_out + i, a + i, b + i);
    double ns_el = (double)(now_ns() - t0) / ((double)ITERS * (double)N);

    printf("eft-twoprod-x86: live_bytes=%zu/46 diffs=%d | witness=%s (p=%08x e=%08x) | exact_R_errs=%d | diff=%d/%d hash=%016llx | %.4f ns/el\n",
           fn_len, bdiff, witness_ok ? "PASS" : "FAIL", f2u(wp[0]), f2u(we[0]), exact_errs,
           diffs, N, (unsigned long long)hash, ns_el);
    return (bdiff || !witness_ok || exact_errs || diffs) ? 1 : 0;
}
