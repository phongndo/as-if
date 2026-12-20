/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * LoRA Low-Rank Adapter Residual Merge (`as_if_lora_merge_rvv_step`,
 * 18th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_lora_merge_rvv_step(float *dst, const float *base, const float *delta,
 *                                  size_t n, float alpha);
 *
 *   a0 = dst, a1 = base, a2 = delta, a3 = n, fa0 = alpha.
 */
    .text
    .globl as_if_lora_merge_rvv_step
    .type as_if_lora_merge_rvv_step, @function
    .p2align 2
as_if_lora_merge_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmv.v.f v2, fa0
    vfmul.vv v1, v2, v1
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_lora_merge_rvv_step, .-as_if_lora_merge_rvv_step
    .section .note.GNU-stack,"",@progbits
