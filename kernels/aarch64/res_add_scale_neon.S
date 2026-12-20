/* 4-wide ARM64 NEON Fused Pre-Norm Residual Add-and-Scale Loop (`as_if_res_add_scale_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_res_add_scale_neon_loop(float *y, float *r, const float *x, size_t n_vec4, float s);
 *
 *   x0 = y, x1 = r, x2 = x, x3 = n_vec4, s0 = s
 *
 * Decoded from raw bytes in `AsIf/AArch64/ResAddScaleNEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/ResAddScale.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/ResAddScaleRVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_res_add_scale_neon_loop
    .p2align 2
_as_if_res_add_scale_neon_loop:
#else
    .text
    .globl as_if_res_add_scale_neon_loop
    .type as_if_res_add_scale_neon_loop, @function
    .p2align 2
as_if_res_add_scale_neon_loop:
#endif
    cbz  x3, .Lras_done
    dup  v2.4s, v0.s[0]
.Lras_loop:
    ldr  q0, [x1]
    ldr  q1, [x2], #16
    fadd v0.4s, v0.4s, v1.4s
    str  q0, [x1], #16
    fmul v0.4s, v0.4s, v2.4s
    str  q0, [x0], #16
    subs x3, x3, #1
    b.ne .Lras_loop
.Lras_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_res_add_scale_neon_loop_end
_as_if_res_add_scale_neon_loop_end:
#else
    .globl as_if_res_add_scale_neon_loop_end
as_if_res_add_scale_neon_loop_end:
    .size as_if_res_add_scale_neon_loop, .-as_if_res_add_scale_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
