/* 4-wide ARM64 NEON Strictly-Unfused BLAS Level-1 AXPBY
 * (`as_if_axpby_neon_loop`, 31st Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_axpby_neon_loop(float *dst, const float *x, const float *y,
 *                              size_t n_vec4, float alpha, float beta);
 *
 *   x0 = dst, x1 = x, x2 = y, x3 = n_vec4, s0 = alpha, s1 = beta.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_axpby_neon_loop
    .p2align 2
_as_if_axpby_neon_loop:
#else
    .text
    .globl as_if_axpby_neon_loop
    .type as_if_axpby_neon_loop, @function
    .p2align 2
as_if_axpby_neon_loop:
#endif
    cbz   x3, .Laxpby_done
    dup   v2.4s, v0.s[0]
    dup   v3.4s, v1.s[0]
.Laxpby_loop:
    ldr   q0, [x1], #16
    ldr   q1, [x2], #16
    fmul  v0.4s, v2.4s, v0.4s
    fmul  v1.4s, v3.4s, v1.4s
    fadd  v0.4s, v0.4s, v1.4s
    str   q0, [x0], #16
    subs  x3, x3, #1
    b.ne  .Laxpby_loop
.Laxpby_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_axpby_neon_loop_end
_as_if_axpby_neon_loop_end:
#else
    .globl as_if_axpby_neon_loop_end
as_if_axpby_neon_loop_end:
    .size as_if_axpby_neon_loop, .-as_if_axpby_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
