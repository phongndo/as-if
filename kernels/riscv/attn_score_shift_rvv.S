/* Bit-exact RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Strictly-Unfused
 * FlashAttention / Softmax Score-Scale + Shift-Max (`as_if_attn_score_shift_rvv_step`,
 * 14th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (LP64D):
 *   void as_if_attn_score_shift_rvv_step(float *dst, const float *qk,
 *                                        size_t n,
 *                                        float inv_sqrt_d, float row_max);
 *
 *   a0 = dst, a1 = qk, a2 = n, fa0 = inv_sqrt_d, fa1 = row_max.
 */
    .text
    .globl as_if_attn_score_shift_rvv_step
    .type as_if_attn_score_shift_rvv_step, @function
    .p2align 2
as_if_attn_score_shift_rvv_step:
    vsetvli  t0, a2, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vfmv.v.f v2, fa0
    vfmv.v.f v3, fa1
    vfmul.vv v0, v2, v0
    vfsub.vv v0, v0, v3
    vse32.v  v0, (a0)
    ret
    .size as_if_attn_score_shift_rvv_step, .-as_if_attn_score_shift_rvv_step
    .section .note.GNU-stack,"",@progbits
