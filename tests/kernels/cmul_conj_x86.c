#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_cmul_conj16_avx512`
 * (76-byte raw ELF `.text`, 21st Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_cmul_conj16_avx512(float *ar, float *ai, const float *br, const float *bi);
extern const uint8_t as_if_cmul_conj16_avx512_end[];

static const uint8_t PROVED_BYTES[76] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48,
    0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe2, 0x62, 0xf1,
    0x74, 0x48, 0x59, 0xeb, 0x62, 0xf1, 0x5c, 0x48,
    0x58, 0xe5, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xea,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xf3, 0x62, 0xf1,
    0x54, 0x48, 0x5c, 0xee, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x27, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x2e,
    0xc5, 0xf8, 0x77, 0xc3
};

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_cmul_conj16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_cmul_conj16_avx512,
                                  (uintptr_t)as_if_cmul_conj16_avx512_end);
        return 2;
    }
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_cmul_conj16_avx512;
    size_t sz = (size_t)(as_if_cmul_conj16_avx512_end - fn_ptr);
    size_t byte_diffs = (sz != sizeof(PROVED_BYTES)) ? sizeof(PROVED_BYTES) : 0;
    if (sz == sizeof(PROVED_BYTES)) {
        for (size_t i = 0; i < sz; ++i)
            if (fn_ptr[i] != PROVED_BYTES[i]) ++byte_diffs;
    }
    if (byte_diffs != 0) {
        fprintf(stderr, "FAIL: live .text byte mismatch (%zu/%zu, sz=%zu)\n",
                byte_diffs, sizeof(PROVED_BYTES), sz);
        return 1;
    }

    /* CE: FMA contraction breaks Hermitian self-product realness Im(z * conj(z)) = 0! */
    float hr[16], hi[16], fr[16], fi[16];
    float a = u2f(0x3f800001u), b = u2f(0x3f800003u);
    for (int i = 0; i < 16; ++i) { hr[i] = a; hi[i] = b; fr[i] = a; fi[i] = b; }
    as_if_cmul_conj16_avx512(hr, hi, fr, fi);
    volatile float ab = a * b;
    float fma_im = fmaf(b, a, -ab);
    if (f2u(hi[0]) != 0x00000000u || f2u(fma_im) != 0x29400000u) {
        fprintf(stderr, "FAIL: Hermitian FMA CE mismatch unfused_im=0x%08x fma_im=0x%08x\n",
                f2u(hi[0]), f2u(fma_im));
        return 1;
    }

    enum { N = 2048 };
    float ar[N], ai[N], br[N], bi[N], rr[N], ri[N];
    uint32_t rng = 0xc011c011u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        ar[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        ai[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        br[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        bi[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        volatile float p1 = ar[i] * br[i], p2 = ai[i] * bi[i];
        volatile float p3 = ai[i] * br[i], p4 = ar[i] * bi[i];
        rr[i] = p1 + p2;
        ri[i] = p3 - p4;
    }
    for (int i = 0; i < N; i += 16)
        as_if_cmul_conj16_avx512(ar + i, ai + i, br + i, bi + i);

    size_t diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        uint32_t ur = f2u(ar[i]), ui = f2u(ai[i]);
        if (ur != f2u(rr[i]) || ui != f2u(ri[i])) ++diffs;
        h ^= ur; h *= 1099511628211ULL;
        h ^= ui; h *= 1099511628211ULL;
    }
    if (diffs != 0) {
        fprintf(stderr, "FAIL: %zu/%d diffs\n", diffs, N);
        return 1;
    }

    enum { REPS = 20000 };
    uint64_t t0 = now_ns();
    for (int rep = 0; rep < REPS; ++rep)
        for (int i = 0; i < N; i += 16)
            as_if_cmul_conj16_avx512(ar + i, ai + i, br + i, bi + i);
    uint64_t dt = now_ns() - t0;
    double ns_el = (double)dt / ((double)REPS * (double)N);
    printf("cmul-conj-x86: PASS (live .text bytes=%zu/%zu diffs=%zu | CE Hermitian Im unfused=0x%08x vs FMA=0x%08x | elems=%d diffs=%zu | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), byte_diffs, f2u(hi[0]), f2u(fma_im),
           N, diffs, (unsigned long long)h, ns_el);
    return 0;
}
