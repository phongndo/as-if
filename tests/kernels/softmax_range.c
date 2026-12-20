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

int main(void) {
    int failed = check(0xc2a86f9e, 0x3ca3d70a, 0x00b1533e);
    failed |= check(0xc2aec7ae, 0, 0x00079566);
    return failed;
}
