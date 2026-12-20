/* Bit-exact ARM64 NEON Strictly-Unfused Deterministic Compensated SGD Loop
 * (`as_if_comp_sgd_neon_loop`, 12th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_comp_sgd_neon_loop(float *w, float *c, const float *g,
 *                                 size_t n_blocks, float neg_lr);
 *
 *   x0 = w (in-place, 4*n_blocks floats), x1 = c (in-place, 4*n_blocks floats),
 *   x2 = g (4*n_blocks floats), x3 = n_blocks, s0 = neg_lr.
 *   Uses only caller-saved v0..v7 (preserves all AAPCS64 v8..v15 and x19..x29).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_comp_sgd_neon_loop
    .p2align 2
_as_if_comp_sgd_neon_loop:
#else
    .text
    .globl as_if_comp_sgd_neon_loop
    .type as_if_comp_sgd_neon_loop, @function
    .p2align 2
as_if_comp_sgd_neon_loop:
#endif
    cbz     x3, .Lcsgd_done
    dup     v7.4s, v0.s[0]
.Lcsgd_loop:
    ldr     q0, [x0]
    ldr     q1, [x1]
    ldr     q2, [x2], #16
    fmul    v2.4s, v7.4s, v2.4s
    fadd    v2.4s, v2.4s, v1.4s
    fadd    v3.4s, v0.4s, v2.4s
    fsub    v4.4s, v3.4s, v0.4s
    fsub    v5.4s, v3.4s, v4.4s
    fsub    v0.4s, v0.4s, v5.4s
    fsub    v2.4s, v2.4s, v4.4s
    fadd    v0.4s, v0.4s, v2.4s
    str     q3, [x0], #16
    str     q0, [x1], #16
    subs    x3, x3, #1
    b.ne    .Lcsgd_loop
.Lcsgd_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_comp_sgd_neon_loop_end
_as_if_comp_sgd_neon_loop_end:
#else
    .globl as_if_comp_sgd_neon_loop_end
as_if_comp_sgd_neon_loop_end:
    .size as_if_comp_sgd_neon_loop, .-as_if_comp_sgd_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
