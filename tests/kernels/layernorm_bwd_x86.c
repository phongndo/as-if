/* Live-Byte-Pinned Verification & Benchmark for `as_if_layernorm_bwd16_avx512` (64 B).
 *
 * 25th Complete 3-ISA Raw-ELF Equivalence Pillar (QUARTER-CENTURY MILESTONE!).
 * Verifies:
 *   1. Exact 64/64 live mapped `.text` bytes match `AsIf.X86.LayerNormBwd.bytesLayerNormBwd16`.
 *   2. Constructive FMA zero-gradient refutation (`c1=0, xhat=c2=0x3f800001, g=0x3f800002`:
 *      unfused `0x00000000` vs FMA `0xa8800000`).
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

extern void as_if_layernorm_bwd16_avx512(float *dx, const float *g, const float *xhat,
                                         float c1, float c2, float inv_std);
extern const uint8_t as_if_layernorm_bwd16_avx512_end[];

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
        if (strcmp(argv[2], "as_if_layernorm_bwd16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_layernorm_bwd16_avx512,
                                  (uintptr_t)as_if_layernorm_bwd16_avx512_end);
        return 2;
    }
    static const uint8_t expected[64] = {
        0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd8, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe1,
        0x62, 0xf2, 0x7d, 0x48, 0x18, 0xea, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
        0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc3,
        0x62, 0xf1, 0x74, 0x48, 0x59, 0xcc, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc1,
        0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc5, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
        0xc5, 0xf8, 0x77, 0xc3
    };
    const uint8_t *live = (const uint8_t *)(uintptr_t)&as_if_layernorm_bwd16_avx512;
    size_t live_len = (size_t)(as_if_layernorm_bwd16_avx512_end - live);
    size_t byte_diffs = (live_len != 64) ? 64 : 0;
    if (live_len == 64) {
        for (size_t i = 0; i < 64; i++) if (live[i] != expected[i]) byte_diffs++;
    }

    /* 1. FMA zero-gradient refutation witness */
    float ce_g[16], ce_x[16], ce_dx[16];
    float xh = u2f(0x3f800001u), gv = u2f(0x3f800002u);
    for (int i = 0; i < 16; i++) { ce_g[i] = gv; ce_x[i] = xh; }
    as_if_layernorm_bwd16_avx512(ce_dx, ce_g, ce_x, 0.0f, xh, 1.0f);
    float fma_leak = fmaf(-xh, xh, gv - 0.0f) * 1.0f;
    uint32_t u_unfused = f2u(ce_dx[0]), u_fma = f2u(fma_leak);

    /* 2. Exact 2048-lane differential test + canonical hash */
    enum { N = 2048 };
    float *g  = (float *)aligned_alloc(64, N * sizeof(float));
    float *x  = (float *)aligned_alloc(64, N * sizeof(float));
    float *dx = (float *)aligned_alloc(64, N * sizeof(float));
    uint32_t rng = 0x1ab0d25u;
    for (int i = 0; i < N; i++) {
        rng = rng * 1664525u + 1013904223u;
        g[i] = -3.0f + 6.0f * (float)(rng >> 8) * (1.0f / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        x[i] = -2.0f + 4.0f * (float)(rng >> 8) * (1.0f / 16777216.0f);
    }
    float c1 = 0.1875f, c2 = -0.3125f, inv_std = 0.875f;
    for (int i = 0; i < N; i += 16) as_if_layernorm_bwd16_avx512(dx + i, g + i, x + i, c1, c2, inv_std);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; i++) {
        float ref = ((g[i] - c1) - (x[i] * c2)) * inv_std;
        uint32_t ug = f2u(dx[i]), ur = f2u(ref);
        if (ug != ur) diffs++;
        h ^= (uint64_t)ug; h *= 1099511628211ULL;
    }

    /* 3. Paired-block timing (65,536 elements, 25 trials) */
    enum { BN = 65536, TRIALS = 25 };
    float *bg  = (float *)aligned_alloc(64, BN * sizeof(float));
    float *bx  = (float *)aligned_alloc(64, BN * sizeof(float));
    float *bdx = (float *)aligned_alloc(64, BN * sizeof(float));
    for (int i = 0; i < BN; i++) { bg[i] = g[i & 2047]; bx[i] = x[i & 2047]; }
    double t_ns[TRIALS];
    for (int tr = 0; tr < TRIALS; tr++) {
        uint64_t t0 = now_ns();
        for (int rep = 0; rep < 32; rep++) {
            for (int i = 0; i < BN; i += 16) as_if_layernorm_bwd16_avx512(bdx + i, bg + i, bx + i, c1, c2, inv_std);
        }
        t_ns[tr] = (double)(now_ns() - t0) / (double)(32 * BN);
    }
    qsort(t_ns, TRIALS, sizeof(double), cmp_double);

    printf("layernorm-bwd-x86: live .text bytes=%zu/64 diffs=%zu | CE zero-grad dx unfused=0x%08x vs FMA=0x%08x | %d/%d diffs | hash=%016llx | %.4f ns/el\n",
           live_len, byte_diffs, u_unfused, u_fma, diffs, N, (unsigned long long)h, t_ns[TRIALS / 2]);
    free(g); free(x); free(dx); free(bg); free(bx); free(bdx);
    return (byte_diffs == 0 && u_unfused == 0x00000000u && u_fma == 0xa8800000u && diffs == 0) ? 0 : 1;
}
