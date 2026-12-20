/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Strictly-Unfused LayerNorm Backward Gradient.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_layernorm_bwd_rvv_step(float *dx, const float *g, const float *xhat,
 *                                     size_t n, float c1, float c2, float inv_std);
 *
 *   a0 = dx, a1 = g, a2 = xhat, a3 = n, fa0 = c1, fa1 = c2, fa2 = inv_std
 */
    .text
    .globl as_if_layernorm_bwd_rvv_step
    .type as_if_layernorm_bwd_rvv_step, @function
    .p2align 2
as_if_layernorm_bwd_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmv.v.f v3, fa0
    vfmv.v.f v4, fa1
    vfmv.v.f v5, fa2
    vfsub.vv v0, v0, v3
    vfmul.vv v1, v1, v4
    vfsub.vv v0, v0, v1
    vfmul.vv v0, v0, v5
    vse32.v  v0, (a0)
    ret
    .size as_if_layernorm_bwd_rvv_step, .-as_if_layernorm_bwd_rvv_step
    .section .note.GNU-stack,"",@progbits
