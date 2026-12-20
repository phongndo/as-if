/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * Deterministic AdamW Pass-2 Decoupled Weight-Decay + Parameter Update
 * (`as_if_adamw_weight_update_rvv_step`, 15th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_adamw_weight_update_rvv_step(float *w, const float *step,
 *                                           size_t n,
 *                                           float wd_scale, float lr_hat);
 *
 *   a0 = w, a1 = step, a2 = n, fa0 = wd_scale, fa1 = lr_hat.
 */
    .text
    .globl as_if_adamw_weight_update_rvv_step
    .type as_if_adamw_weight_update_rvv_step, @function
    .p2align 2
as_if_adamw_weight_update_rvv_step:
    vsetvli  t0, a2, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vfmv.v.f v2, fa0
    vfmv.v.f v3, fa1
    vfmul.vv v0, v2, v0
    vfmul.vv v1, v3, v1
    vfsub.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_adamw_weight_update_rvv_step, .-as_if_adamw_weight_update_rvv_step
    .section .note.GNU-stack,"",@progbits
