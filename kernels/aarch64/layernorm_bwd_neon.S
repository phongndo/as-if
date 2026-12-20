/* 4-wide ARM64 NEON Strictly-Unfused LayerNorm Backward Gradient (`as_if_layernorm_bwd_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_layernorm_bwd_neon_loop(float *dx, const float *g, const float *xhat,
 *                                      size_t n_vec4, float c1, float c2, float inv_std);
 *
 *   x0 = dx, x1 = g, x2 = xhat, x3 = n_vec4, s0 = c1, s1 = c2, s2 = inv_std
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_layernorm_bwd_neon_loop
    .p2align 2
_as_if_layernorm_bwd_neon_loop:
#else
    .text
    .globl as_if_layernorm_bwd_neon_loop
    .type as_if_layernorm_bwd_neon_loop, @function
    .p2align 2
as_if_layernorm_bwd_neon_loop:
#endif
    cbz  x3, .Llnb_done
    dup  v3.4s, v0.s[0]
    dup  v4.4s, v1.s[0]
    dup  v5.4s, v2.s[0]
.Llnb_loop:
    ldr  q0, [x1], #16
    ldr  q1, [x2], #16
    fsub v0.4s, v0.4s, v3.4s
    fmul v1.4s, v1.4s, v4.4s
    fsub v0.4s, v0.4s, v1.4s
    fmul v0.4s, v0.4s, v5.4s
    str  q0, [x0], #16
    subs x3, x3, #1
    b.ne .Llnb_loop
.Llnb_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_layernorm_bwd_neon_loop_end
_as_if_layernorm_bwd_neon_loop_end:
#else
    .globl as_if_layernorm_bwd_neon_loop_end
as_if_layernorm_bwd_neon_loop_end:
    .size as_if_layernorm_bwd_neon_loop, .-as_if_layernorm_bwd_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
