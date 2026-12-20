/* 4-wide ARM64 NEON Ogita-Rump-Oishi Dot2 Compensated Multiply-Accumulate Loop
 * (`as_if_eft_comp_fma_neon_loop`, 34th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_eft_comp_fma_neon_loop(float *s_io, float *c_io, const float *a, const float *b, size_t n_vec4);
 *
 *   x0 = s_io   (4*n_vec4 floats, in-place primary accumulator s <- h)
 *   x1 = c_io   (4*n_vec4 floats, in-place error accumulator c <- c + (pi + sig))
 *   x2 = a      (4*n_vec4 floats)
 *   x3 = b      (4*n_vec4 floats)
 *   x4 = n_vec4 (number of 4-float NEON vectors)
 *
 * Uses only caller-saved v0..v6 (preserves AAPCS64 v8..v15 and x19..x29).
 * Decoded from raw bytes in `AsIf/AArch64/EFTCompFMANEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/EFTCompFMA.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/EFTCompFMARVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_eft_comp_fma_neon_loop
    .p2align 2
_as_if_eft_comp_fma_neon_loop:
#else
    .text
    .globl as_if_eft_comp_fma_neon_loop
    .type as_if_eft_comp_fma_neon_loop, @function
    .p2align 2
as_if_eft_comp_fma_neon_loop:
#endif
    cbz  x4, .Lcfma_done
.Lcfma_loop:
    ldr  q0, [x2], #16
    ldr  q1, [x3], #16
    ldr  q2, [x0]
    ldr  q3, [x1]
    fmul v4.4s, v0.4s, v1.4s
    fneg v5.4s, v4.4s
    fmla v5.4s, v0.4s, v1.4s
    fadd v0.4s, v2.4s, v4.4s
    fsub v1.4s, v0.4s, v2.4s
    fsub v6.4s, v0.4s, v1.4s
    fsub v2.4s, v2.4s, v6.4s
    fsub v4.4s, v4.4s, v1.4s
    fadd v2.4s, v2.4s, v4.4s
    fadd v5.4s, v5.4s, v2.4s
    fadd v3.4s, v3.4s, v5.4s
    str  q0, [x0], #16
    str  q3, [x1], #16
    subs x4, x4, #1
    b.ne .Lcfma_loop
.Lcfma_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_eft_comp_fma_neon_loop_end
_as_if_eft_comp_fma_neon_loop_end:
#else
    .globl as_if_eft_comp_fma_neon_loop_end
as_if_eft_comp_fma_neon_loop_end:
    .size as_if_eft_comp_fma_neon_loop, .-as_if_eft_comp_fma_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
