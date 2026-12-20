/* 4-wide ARM64 NEON Non-Contracted Cooley-Tukey Radix-2 FFT Butterfly Loop (`as_if_fft_bfly_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_fft_bfly_neon_loop(float *ar, float *ai, float *br, float *bi,
 *                                 const float *wr, const float *wi, size_t n_vec4);
 *
 *   x0 = ar, x1 = ai, x2 = br, x3 = bi, x4 = wr, x5 = wi, x6 = n_vec4
 *
 * Strictly unfused (`fmul` + `fsub` / `fadd`, NO FMA contraction)!
 * Decoded from raw bytes in `AsIf/AArch64/FFTBflyNEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/FFTBfly.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/FFTBflyRVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_fft_bfly_neon_loop
    .p2align 2
_as_if_fft_bfly_neon_loop:
#else
    .text
    .globl as_if_fft_bfly_neon_loop
    .type as_if_fft_bfly_neon_loop, @function
    .p2align 2
as_if_fft_bfly_neon_loop:
#endif
    cbz  x6, .Lfft_done
.Lfft_loop:
    ldr  q0, [x0]
    ldr  q1, [x1]
    ldr  q2, [x2]
    ldr  q3, [x3]
    ldr  q4, [x4], #16
    ldr  q5, [x5], #16
    fmul v6.4s, v2.4s, v4.4s
    fmul v7.4s, v3.4s, v5.4s
    fsub v6.4s, v6.4s, v7.4s
    fmul v7.4s, v2.4s, v5.4s
    fmul v16.4s, v3.4s, v4.4s
    fadd v7.4s, v7.4s, v16.4s
    fadd v2.4s, v0.4s, v6.4s
    fsub v0.4s, v0.4s, v6.4s
    fadd v3.4s, v1.4s, v7.4s
    fsub v1.4s, v1.4s, v7.4s
    str  q2, [x0], #16
    str  q3, [x1], #16
    str  q0, [x2], #16
    str  q1, [x3], #16
    subs x6, x6, #1
    b.ne .Lfft_loop
.Lfft_done:
    ret
#if !defined(__APPLE__)
    .size as_if_fft_bfly_neon_loop, .-as_if_fft_bfly_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
