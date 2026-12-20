/* 4-wide ARM64 NEON Pure-FP32 48-Bit Double-Float Division (`as_if_df_div_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_df_div_neon_loop(float *xh_io, float *xl_io, const float *yh, const float *yl, size_t n_vec4);
 *
 * Decoded from raw bytes in `AsIf/AArch64/DFDivNEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/DFDiv.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/DFDivRVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_df_div_neon_loop
    .p2align 2
_as_if_df_div_neon_loop:
#else
    .text
    .globl as_if_df_div_neon_loop
    .type as_if_df_div_neon_loop, @function
    .p2align 2
as_if_df_div_neon_loop:
#endif
    cbz  x4, .Ldfdiv_done
.Ldfdiv_loop:
    ldr  q0, [x0]
    ldr  q1, [x1]
    ldr  q2, [x2], #16
    ldr  q3, [x3], #16
    fdiv v4.4s, v0.4s, v2.4s
    fneg v5.4s, v4.4s
    fmla v0.4s, v5.4s, v2.4s
    fadd v0.4s, v0.4s, v1.4s
    fmla v0.4s, v5.4s, v3.4s
    fdiv v5.4s, v0.4s, v2.4s
    fadd v0.4s, v4.4s, v5.4s
    fsub v1.4s, v0.4s, v4.4s
    fsub v1.4s, v5.4s, v1.4s
    str  q0, [x0], #16
    str  q1, [x1], #16
    subs x4, x4, #1
    b.ne .Ldfdiv_loop
.Ldfdiv_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_df_div_neon_loop_end
_as_if_df_div_neon_loop_end:
#else
    .globl as_if_df_div_neon_loop_end
as_if_df_div_neon_loop_end:
    .size as_if_df_div_neon_loop, .-as_if_df_div_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
