/* Bit-exact ARM64 NEON Strictly-Unfused Deterministic AdamW Pass-2 Decoupled Weight-Decay +
 * Parameter Update Loop (`as_if_adamw_weight_update_neon_loop`, 15th Complete 3-ISA Raw-ELF
 * Equivalence Pillar — Completing ALL of AdamW in Raw Decoded 3-ISA Machine Code!).
 *
 * Signature (AAPCS64):
 *   void as_if_adamw_weight_update_neon_loop(float *w, const float *step,
 *                                            size_t n_blocks,
 *                                            float wd_scale, float lr_hat);
 *
 *   x0 = w, x1 = step, x2 = n_blocks, s0 = wd_scale, s1 = lr_hat.
 *   Uses only caller-saved v0..v3 (preserves all AAPCS64 v8..v15 and x19..x29).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_adamw_weight_update_neon_loop
    .p2align 2
_as_if_adamw_weight_update_neon_loop:
#else
    .text
    .globl as_if_adamw_weight_update_neon_loop
    .type as_if_adamw_weight_update_neon_loop, @function
    .p2align 2
as_if_adamw_weight_update_neon_loop:
#endif
    cbz     x2, .Lawu_done
    dup     v2.4s, v0.s[0]
    dup     v3.4s, v1.s[0]
.Lawu_loop:
    ldr     q0, [x0]
    ldr     q1, [x1], #16
    fmul    v0.4s, v2.4s, v0.4s
    fmul    v1.4s, v3.4s, v1.4s
    fsub    v0.4s, v0.4s, v1.4s
    str     q0, [x0], #16
    subs    x2, x2, #1
    b.ne    .Lawu_loop
.Lawu_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_adamw_weight_update_neon_loop_end
_as_if_adamw_weight_update_neon_loop_end:
#else
    .globl as_if_adamw_weight_update_neon_loop_end
as_if_adamw_weight_update_neon_loop_end:
    .size as_if_adamw_weight_update_neon_loop, .-as_if_adamw_weight_update_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
