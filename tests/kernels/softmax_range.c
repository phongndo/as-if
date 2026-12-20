// Regression for moving a scale from the weight to the reciprocal.
// Every row consists of 16 copies of each of two scores.
#include <stdio.h>
#include "../../kernels/x86_64/llm_softmax.h"

static int check(uint32_t x, uint32_t y, uint32_t want) {
    float scores[32], scalar[32], global[32], simd[32];
    for (int j = 0; j < 32; ++j) scores[j] = asif_sm_u2f(j < 16 ? x : y);
    asif_softmax_twopass_scalar(scores, global, 32);
    asif_softmax_online_pow2_scalar(scores, scalar, 32, 16);
    asif_softmax_online_pow2_avx512(scores, simd, 32);
    printf("x=%08x y=%08x global=%08x scalar=%08x avx512=%08x\n",
           x, y, asif_sm_f2u(global[0]), asif_sm_f2u(scalar[0]), asif_sm_f2u(simd[0]));
    return asif_sm_f2u(scalar[0]) != want || memcmp(simd, scalar, sizeof(simd)) ||
           memcmp(global, scalar, sizeof(simd));
}

static uint32_t random_word(uint32_t *state) {
    *state = *state * 1664525u + 1013904223u;
    return *state;
}

static int compare_rows(void) {
    enum { Max = 8208, D = 16 };
    static float scores[Max], v[Max*D], ref[Max], got[Max];
    uint32_t state = 0x546bc23u;
    for (int i = 0; i < Max*D; ++i) {
        uint32_t bits = random_word(&state) & 0x807fffffu;
        v[i] = asif_sm_u2f(bits | ((1u + random_word(&state) % 211) << 23));
    }
    unsigned long long outputs = 0;
    for (int test = 0; test < 4096; ++test) {
        int n = test < 4094 ? 16 * (1 + test % 31) : Max - (test % 2) * 16;
        int gap = test % 301;
        for (int j = 0; j < n; ++j) {
            int e = (int)(random_word(&state) % (gap + 1u));
            float frac = (float)(random_word(&state) >> 8) * 0x1p-24f - 0.5f;
            scores[j] = ((float)e + frac) * 0x1.62e43p-1f;
        }
        asif_softmax_online_pow2_scalar(scores, ref, n, 16 * (1 + test % 13));
        asif_softmax_online_pow2_avx512(scores, got, n);
        if (memcmp(ref, got, n * sizeof(float))) {
            fprintf(stderr, "softmax row %d differs\n", test);
            return 1;
        }
        asif_attn_online_pow2_scalar(scores, v, ref, n, D, 16 * (1 + test % 7));
        asif_attn_online_pow2_avx512(scores, v, got, n, D);
        if (memcmp(ref, got, D * sizeof(float))) {
            fprintf(stderr, "attention row %d differs\n", test);
            return 1;
        }
        outputs += n + D;
    }
    printf("online scalar vs AVX-512 checked=%llu\n", outputs);
    return 0;
}

int main(void) {
    int failed = check(0xc2a86f9e, 0x3ca3d70a, 0x00b1533e);
    failed |= check(0xc2aec7ae, 0, 0x00079566);
    return failed | compare_rows();
}
