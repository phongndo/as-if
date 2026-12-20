/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Strictly-Unfused RMSNorm Backward Gradient.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_rmsnorm_bwd_rvv_step(float *dx, const float *dy, const float *g,
 *                                   const float *x, size_t n, float c, float inv_rms);
 *
 *   a0 = dx, a1 = dy, a2 = g, a3 = x, a4 = n, fa0 = c, fa1 = inv_rms
 */
    .text
    .globl as_if_rmsnorm_bwd_rvv_step
    .type as_if_rmsnorm_bwd_rvv_step, @function
    .p2align 2
as_if_rmsnorm_bwd_rvv_step:
    vsetvli  t0, a4, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vle32.v  v2, (a3)
    vfmv.v.f v4, fa0
    vfmv.v.f v5, fa1
    vfmul.vv v0, v0, v1
    vfmul.vv v2, v2, v4
    vfsub.vv v0, v0, v2
    vfmul.vv v0, v0, v5
    vse32.v  v0, (a0)
    ret
    .size as_if_rmsnorm_bwd_rvv_step, .-as_if_rmsnorm_bwd_rvv_step
    .section .note.GNU-stack,"",@progbits
