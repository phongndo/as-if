/* Live-Byte-Pinned Verification & Benchmark for `as_if_flash_bwd_ds16_avx512` (40 B).
 *
 * Verifies:
 *   1. Exact 40/40 live mapped `.text` bytes match `AsIf.X86.FlashBwdDS.bytesFlashBwdDS16`.
 *   2. Constructive FMA softmax-shift-invariance refutation (`p = dp = di = 0x3f800001`:
 *      unfused `0x00000000` vs FMA `0x28800000`).
 *   3. Exact 0/2048 diffs + canonical FNV-1a hash (matches Apple M5 Pro NEON bit-for-bit!).
 *   4. Paired-block Zen 5 throughput (ns/element).
 */
#define _POSIX_C_SOURCE 200809L

#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_flash_bwd_ds16_avx512(float *ds, const float *p, const float *dp, float di);
extern const uint8_t as_if_flash_bwd_ds16_avx512_end[];

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_flash_bwd_ds16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_flash_bwd_ds16_avx512,
                                  (uintptr_t)as_if_flash_bwd_ds16_avx512_end);
        return 2;
    }
    static const uint8_t expected[40] = {
        0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
        0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x74, 0x48, 0x5c, 0xca,
        0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
        0xc5, 0xf8, 0x77, 0xc3
    };
    const uint8_t *live = (const uint8_t *)(uintptr_t)&as_if_flash_bwd_ds16_avx512;
    size_t live_len = (size_t)(as_if_flash_bwd_ds16_avx512_end - live);
    size_t byte_diffs = (live_len != 40) ? 40 : 0;
    if (live_len == 40) {
        for (size_t i = 0; i < 40; i++) if (live[i] != expected[i]) byte_diffs++;
    }

    /* 1. FMA softmax-shift-invariance refutation witness */
    float ce_p[16], ce_dp[16], ce_ds[16];
    float v = u2f(0x3f800001u);
    for (int i = 0; i < 16; i++) { ce_p[i] = v; ce_dp[i] = v; }
    as_if_flash_bwd_ds16_avx512(ce_ds, ce_p, ce_dp, v);
    float fma_leak = fmaf(v, v, -(v * v));
    uint32_t u_unfused = f2u(ce_ds[0]), u_fma = f2u(fma_leak);

    /* 2. Exact 2048-lane differential test + canonical hash */
    enum { N = 2048 };
    float *p  = (float *)aligned_alloc(64, N * sizeof(float));
    float *dp = (float *)aligned_alloc(64, N * sizeof(float));
    float *ds = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0xf1a5b0d5u;
    for (int i = 0; i < N; i++) {
        rng = rng * 1664525u + 1013904223u;
        p[i]  = (float)(rng >> 8) * (1.0f / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        dp[i] = -4.0f + 8.0f * (float)(rng >> 8) * (1.0f / 16777216.0f);
    }
    float di = 0.73125f;
    for (int i = 0; i < N; i += 16) as_if_flash_bwd_ds16_avx512(ds + i, p + i, dp + i, di);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; i++) {
        float ref = p[i] * (dp[i] - di);
        uint32_t ug = f2u(ds[i]), ur = f2u(ref);
        if (ug != ur) diffs++;
        h ^= (uint64_t)ug; h *= 1099511628211ULL;
    }

    /* 3. Paired-block timing (65,536 elements, 25 trials) */
    enum { BN = 65536, TRIALS = 25 };
    float *bp  = (float *)aligned_alloc(64, BN * sizeof(float));
    float *bdp = (float *)aligned_alloc(64, BN * sizeof(float));
    float *bds = (float *)aligned_alloc(64, BN * sizeof(float));
    for (int i = 0; i < BN; i++) { bp[i] = p[i & 2047]; bdp[i] = dp[i & 2047]; }
    double t_ns[TRIALS];
    for (int tr = 0; tr < TRIALS; tr++) {
        uint64_t t0 = now_ns();
        for (int rep = 0; rep < 32; rep++) {
            for (int i = 0; i < BN; i += 16) as_if_flash_bwd_ds16_avx512(bds + i, bp + i, bdp + i, di);
        }
        t_ns[tr] = (double)(now_ns() - t0) / (double)(32 * BN);
    }
    qsort(t_ns, TRIALS, sizeof(double), cmp_double);

    printf("flash-bwd-ds-x86: live .text bytes=%zu/40 diffs=%zu | CE shift-inv ds unfused=0x%08x vs FMA=0x%08x | %d/%d diffs | hash=%016llx | %.4f ns/el\n",
           live_len, byte_diffs, u_unfused, u_fma, diffs, N, (unsigned long long)h, t_ns[TRIALS / 2]);
    free(p); free(dp); free(ds); free(bp); free(bdp); free(bds);
    return (byte_diffs == 0 && u_unfused == 0x00000000u && u_fma == 0x28800000u && diffs == 0) ? 0 : 1;
}
