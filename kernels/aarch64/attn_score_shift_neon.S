/* Bit-exact ARM64 NEON Strictly-Unfused FlashAttention / Softmax Score-Scale + Shift-Max
 * (`as_if_attn_score_shift_neon_loop`, 14th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_attn_score_shift_neon_loop(float *dst, const float *qk,
 *                                         size_t n_blocks,
 *                                         float inv_sqrt_d, float row_max);
 *
 *   x0 = dst, x1 = qk, x2 = n_blocks, s0 = inv_sqrt_d, s1 = row_max.
 *   Uses only caller-saved v0..v3 (preserves all AAPCS64 v8..v15 and x19..x29).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_attn_score_shift_neon_loop
    .p2align 2
_as_if_attn_score_shift_neon_loop:
#else
    .text
    .globl as_if_attn_score_shift_neon_loop
    .type as_if_attn_score_shift_neon_loop, @function
    .p2align 2
as_if_attn_score_shift_neon_loop:
#endif
    cbz     x2, .Lattn_done
    dup     v2.4s, v0.s[0]
    dup     v3.4s, v1.s[0]
.Lattn_loop:
    ldr     q0, [x1], #16
    fmul    v0.4s, v2.4s, v0.4s
    fsub    v0.4s, v0.4s, v3.4s
    str     q0, [x0], #16
    subs    x2, x2, #1
    b.ne    .Lattn_loop
.Lattn_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_attn_score_shift_neon_loop_end
_as_if_attn_score_shift_neon_loop_end:
#else
    .globl as_if_attn_score_shift_neon_loop_end
as_if_attn_score_shift_neon_loop_end:
    .size as_if_attn_score_shift_neon_loop, .-as_if_attn_score_shift_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
