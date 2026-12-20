// Replay the two-row causal attention operation order from scilin_det_train.c.
// Q[1] and V[0] have just a leading one. K[0] has leading word be28e497.
// K[1], V[1], dO[0] are zero. dO[1] has just a leading one. Padding
// to D=64 contributes only +0, and Dot2 has zero residual for all products.
#include "math_core_cr.h"
#include <stdio.h>

int main(void) {
    float x = asif_mc_u2f(0x3b429d37);
    float y = asif_mc_u2f(0xbe28e497) * asif_mc_u2f(0x3e38aa3b);
    float a = as_if_exp2f_cr(x);
    float b = as_if_exp2f_cr(y);
    float lsum = b + as_if_exp2f_cr(0);
    float p = b * (1.0f / lsum);
    printf("exp2(+x)=%08x score=%08x exp2(score)=%08x denominator=%08x "
           "P[1,0]=O[1,0]=dV[0,0]=%08x\n",
           asif_mc_f2u(a), asif_mc_f2u(y), asif_mc_f2u(b), asif_mc_f2u(lsum),
           asif_mc_f2u(p));
    return asif_mc_f2u(a) != 0x3f804385 || asif_mc_f2u(y) != 0xbcf3a937 ||
           asif_mc_f2u(b) != 0x3f7ac6b1 || asif_mc_f2u(lsum) != 0x3ffd6358 ||
           asif_mc_f2u(p) != 0x3efd5c74;
}
