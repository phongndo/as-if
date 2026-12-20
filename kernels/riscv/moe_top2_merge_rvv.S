/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * Top-2 Mixture-of-Experts Weighted Dispatch Merge (`as_if_moe_top2_merge_rvv_step`,
 * 17th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_moe_top2_merge_rvv_step(float *dst, const float *e0, const float *e1,
 *                                      size_t n, float w0, float w1);
 *
 *   a0 = dst, a1 = e0, a2 = e1, a3 = n, fa0 = w0, fa1 = w1.
 */
    .text
    .globl as_if_moe_top2_merge_rvv_step
    .type as_if_moe_top2_merge_rvv_step, @function
    .p2align 2
as_if_moe_top2_merge_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmv.v.f v2, fa0
    vfmv.v.f v3, fa1
    vfmul.vv v0, v2, v0
    vfmul.vv v1, v3, v1
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_moe_top2_merge_rvv_step, .-as_if_moe_top2_merge_rvv_step
    .section .note.GNU-stack,"",@progbits
