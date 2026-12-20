/* TwoProductFMA, n_vec4 blocks of four lanes, AAPCS64.
 *   void as_if_eft_twoprod_neon_loop(float *p_out, float *e_out, const float *a, const float *b, size_t n_vec4);
 *
 * For finite inputs, a finite product p, round-to-nearest ties-to-even
 * and gradual underflow, e = fma(a,b,-p) recovers the error exactly
 * iff a*b is an integer multiple of the least subnormal. Otherwise
 * p+e is the nearest such multiple, with ties to even.
 * See docs/product-errors.md and AsIf/Optimizations/TwoProdExecution.lean.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_eft_twoprod_neon_loop
    .p2align 2
_as_if_eft_twoprod_neon_loop:
#else
    .text
    .globl as_if_eft_twoprod_neon_loop
    .type as_if_eft_twoprod_neon_loop, @function
    .p2align 2
as_if_eft_twoprod_neon_loop:
#endif
    cbz  x4, .Ltwoprod_done
.Ltwoprod_loop:
    ldr  q0, [x2], #16
    ldr  q1, [x3], #16
    fmul v2.4s, v0.4s, v1.4s
    fneg v3.4s, v2.4s
    fmla v3.4s, v0.4s, v1.4s
    str  q2, [x0], #16
    str  q3, [x1], #16
    subs x4, x4, #1
    b.ne .Ltwoprod_loop
.Ltwoprod_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_eft_twoprod_neon_loop_end
_as_if_eft_twoprod_neon_loop_end:
#else
    .globl as_if_eft_twoprod_neon_loop_end
as_if_eft_twoprod_neon_loop_end:
    .size as_if_eft_twoprod_neon_loop, .-as_if_eft_twoprod_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
