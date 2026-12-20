/* 4-wide ARM64 NEON Strictly-Unfused Softmax-Cross-Entropy Backward Gradient (`as_if_ce_bwd_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_ce_bwd_neon_loop(float *dx, const float *p, const float *y, size_t n_vec4, float scale);
 *
 *   x0 = dx, x1 = p, x2 = y, x3 = n_vec4, s0 = scale
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_ce_bwd_neon_loop
    .p2align 2
_as_if_ce_bwd_neon_loop:
#else
    .text
    .globl as_if_ce_bwd_neon_loop
    .type as_if_ce_bwd_neon_loop, @function
    .p2align 2
as_if_ce_bwd_neon_loop:
#endif
    cbz  x3, .Lce_done
    dup  v2.4s, v0.s[0]
.Lce_loop:
    ldr  q0, [x1], #16
    ldr  q1, [x2], #16
    fsub v0.4s, v0.4s, v1.4s
    fmul v0.4s, v0.4s, v2.4s
    str  q0, [x0], #16
    subs x3, x3, #1
    b.ne .Lce_loop
.Lce_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_ce_bwd_neon_loop_end
_as_if_ce_bwd_neon_loop_end:
#else
    .globl as_if_ce_bwd_neon_loop_end
as_if_ce_bwd_neon_loop_end:
    .size as_if_ce_bwd_neon_loop, .-as_if_ce_bwd_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
