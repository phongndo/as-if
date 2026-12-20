/* 4-wide ARM64 NEON Strictly-Unfused Two-Output SwiGLU Bilinear Backward
 * (`as_if_swiglu_bwd_neon_loop`, 30th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_swiglu_bwd_neon_loop(
 *       float *dgate, float *dup,
 *       const float *dy, const float *gate, const float *up,
 *       size_t n_vec4);
 *
 *   x0 = dgate, x1 = dup, x2 = dy, x3 = gate, x4 = up, x5 = n_vec4.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_swiglu_bwd_neon_loop
    .p2align 2
_as_if_swiglu_bwd_neon_loop:
#else
    .text
    .globl as_if_swiglu_bwd_neon_loop
    .type as_if_swiglu_bwd_neon_loop, @function
    .p2align 2
as_if_swiglu_bwd_neon_loop:
#endif
    cbz   x5, .Lswb_done
.Lswb_loop:
    ldr   q0, [x2], #16
    ldr   q1, [x3], #16
    ldr   q2, [x4], #16
    fmul  v2.4s, v0.4s, v2.4s
    fmul  v1.4s, v0.4s, v1.4s
    str   q2, [x0], #16
    str   q1, [x1], #16
    subs  x5, x5, #1
    b.ne  .Lswb_loop
.Lswb_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_swiglu_bwd_neon_loop_end
_as_if_swiglu_bwd_neon_loop_end:
#else
    .globl as_if_swiglu_bwd_neon_loop_end
as_if_swiglu_bwd_neon_loop_end:
    .size as_if_swiglu_bwd_neon_loop, .-as_if_swiglu_bwd_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
