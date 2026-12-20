// Two equal-size chunks. Expected words differ even if the two *tile*
// summaries can be rescaled exactly. See docs/attention-boundary.md.
#include <stdio.h>

#include "../../kernels/x86_64/llm_softmax.h"

int main(void) {
    float scores[32] = {0}, values[32], global, online;
    for (int i = 0; i < 32; ++i) {
        if (i < 16) scores[i] = asif_sm_u2f(0xbf317218);
        values[i] = asif_sm_u2f(0x00800001);
    }
    asif_attn_twopass_scalar(scores, values, &global, 32, 1);
    asif_attn_online_pow2_scalar(scores, values, &online, 32, 1, 16);
    printf("global=%08x online=%08x\n", asif_sm_f2u(global), asif_sm_f2u(online));
    return asif_sm_f2u(global) != 0x00800001 || asif_sm_f2u(online) != 0x00800002;
}
