/* 4-wide ARM64 NEON Hardware-FMA Two-Output Error-Free Multiplication (`as_if_eft_twoprod_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_eft_twoprod_neon_loop(float *p_out, float *e_out, const float *a, const float *b, size_t n_vec4);
 *
 *   x0 = p_out  (4*n_vec4 floats: p = fl(a * b))
 *   x1 = e_out  (4*n_vec4 floats: exact rounding error e = fma(a, b, -p))
 *   x2 = a      (4*n_vec4 floats)
 *   x3 = b      (4*n_vec4 floats)
 *   x4 = n_vec4 (number of 4-float NEON vectors)
 *
 * Decoded from raw bytes in `AsIf/AArch64/EFT2ProdNEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/EFT2Prod.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/EFT2ProdRVV.lean`).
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
