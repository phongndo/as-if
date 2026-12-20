/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Strictly-Unfused Softmax-Cross-Entropy Backward Gradient.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_ce_bwd_rvv_step(float *dx, const float *p, const float *y, size_t n, float scale);
 *
 *   a0 = dx, a1 = p, a2 = y, a3 = n, fa0 = scale
 */
    .text
    .globl as_if_ce_bwd_rvv_step
    .type as_if_ce_bwd_rvv_step, @function
    .p2align 2
as_if_ce_bwd_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmv.v.f v2, fa0
    vfsub.vv v0, v0, v1
    vfmul.vv v0, v0, v2
    vse32.v  v0, (a0)
    ret
    .size as_if_ce_bwd_rvv_step, .-as_if_ce_bwd_rvv_step
    .section .note.GNU-stack,"",@progbits
