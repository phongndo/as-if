/* Bit-exact ARM64 NEON Strictly-Unfused SwiGLU Gated-MLP Residual Epilogue Loop
 * (`as_if_swiglu_res_neon_loop`, 16th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_swiglu_res_neon_loop(float *res, const float *gate, const float *up,
 *                                   size_t n_blocks);
 *
 *   x0 = res, x1 = gate, x2 = up, x3 = n_blocks.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_swiglu_res_neon_loop
    .p2align 2
_as_if_swiglu_res_neon_loop:
#else
    .text
    .globl as_if_swiglu_res_neon_loop
    .type as_if_swiglu_res_neon_loop, @function
    .p2align 2
as_if_swiglu_res_neon_loop:
#endif
    cbz     x3, .Lswg_done
.Lswg_loop:
    ldr     q0, [x0]
    ldr     q1, [x1], #16
    ldr     q2, [x2], #16
    fmul    v1.4s, v1.4s, v2.4s
    fadd    v0.4s, v0.4s, v1.4s
    str     q0, [x0], #16
    subs    x3, x3, #1
    b.ne    .Lswg_loop
.Lswg_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_swiglu_res_neon_loop_end
_as_if_swiglu_res_neon_loop_end:
#else
    .globl as_if_swiglu_res_neon_loop_end
as_if_swiglu_res_neon_loop_end:
    .size as_if_swiglu_res_neon_loop, .-as_if_swiglu_res_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
