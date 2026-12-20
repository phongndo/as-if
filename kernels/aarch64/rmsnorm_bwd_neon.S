/* 4-wide ARM64 NEON Strictly-Unfused RMSNorm Backward Gradient Loop (`as_if_rmsnorm_bwd_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_rmsnorm_bwd_neon_loop(float *dx, const float *dy, const float *g,
 *                                    const float *x, size_t n_vec4, float c, float inv_rms);
 *
 *   x0 = dx, x1 = dy, x2 = g, x3 = x, x4 = n_vec4, s0 = c, s1 = inv_rms
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_rmsnorm_bwd_neon_loop
    .p2align 2
_as_if_rmsnorm_bwd_neon_loop:
#else
    .text
    .globl as_if_rmsnorm_bwd_neon_loop
    .type as_if_rmsnorm_bwd_neon_loop, @function
    .p2align 2
as_if_rmsnorm_bwd_neon_loop:
#endif
    cbz  x4, .Lrb_done
    dup  v4.4s, v0.s[0]
    dup  v5.4s, v1.s[0]
.Lrb_loop:
    ldr  q0, [x1], #16
    ldr  q1, [x2], #16
    ldr  q2, [x3], #16
    fmul v0.4s, v0.4s, v1.4s
    fmul v2.4s, v2.4s, v4.4s
    fsub v0.4s, v0.4s, v2.4s
    fmul v0.4s, v0.4s, v5.4s
    str  q0, [x0], #16
    subs x4, x4, #1
    b.ne .Lrb_loop
.Lrb_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_rmsnorm_bwd_neon_loop_end
_as_if_rmsnorm_bwd_neon_loop_end:
#else
    .globl as_if_rmsnorm_bwd_neon_loop_end
as_if_rmsnorm_bwd_neon_loop_end:
    .size as_if_rmsnorm_bwd_neon_loop, .-as_if_rmsnorm_bwd_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
