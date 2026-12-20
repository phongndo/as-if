/* 4-wide ARM64 NEON Strictly-Unfused Heavy-Ball Momentum SGD Step
 * (`as_if_momentum_sgd_neon_loop`, 29th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_momentum_sgd_neon_loop(
 *       float *w_out, float *v_out,
 *       const float *w_in, const float *v_in, const float *g,
 *       size_t n_vec4, float mu, float lr);
 *
 *   x0 = w_out, x1 = v_out, x2 = w_in, x3 = v_in, x4 = g, x5 = n_vec4,
 *   s0 = mu, s1 = lr.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_momentum_sgd_neon_loop
    .p2align 2
_as_if_momentum_sgd_neon_loop:
#else
    .text
    .globl as_if_momentum_sgd_neon_loop
    .type as_if_momentum_sgd_neon_loop, @function
    .p2align 2
as_if_momentum_sgd_neon_loop:
#endif
    cbz   x5, .Lmsgd_done
    dup   v3.4s, v0.s[0]
    dup   v4.4s, v1.s[0]
.Lmsgd_loop:
    ldr   q0, [x2], #16
    ldr   q1, [x3], #16
    ldr   q2, [x4], #16
    fmul  v1.4s, v3.4s, v1.4s
    fadd  v1.4s, v1.4s, v2.4s
    str   q1, [x1], #16
    fmul  v2.4s, v4.4s, v1.4s
    fsub  v0.4s, v0.4s, v2.4s
    str   q0, [x0], #16
    subs  x5, x5, #1
    b.ne  .Lmsgd_loop
.Lmsgd_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_momentum_sgd_neon_loop_end
_as_if_momentum_sgd_neon_loop_end:
#else
    .globl as_if_momentum_sgd_neon_loop_end
as_if_momentum_sgd_neon_loop_end:
    .size as_if_momentum_sgd_neon_loop, .-as_if_momentum_sgd_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
