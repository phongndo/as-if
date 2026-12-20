/*
 * Raw-ELF Verified 16-Lane AVX-512 FMA Compensated Dot2 Kernel (`as-if`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_dot2_avx512_loop(
 *       const float *a,   // rdi: n * 16 binary32 elements
 *       const float *b,   // rsi: n * 16 binary32 elements
 *       float       *out, // rdx: 32 binary32 elements [s_hi[0..15], c_lo[0..15]]
 *       size_t       n    // rcx: number of 16-float chunks
 *   );
 *
 * Implements Ogita-Rump-Oishi (2005) Algorithm 5.3 (Dot2) in 16 parallel
 * AVX-512 lanes using exact hardware FMA TwoProd (`vmulps` + `vfmsub231ps`)
 * and exact Knuth TwoSum (`vaddps` + 4x `vsubps` + `vaddps`).
 *
 * Decoded byte-for-byte in AsIf/X86/EFTDot2.lean and live-pinned on physical
 * AMD Zen 5 via tools/check_text.py.
 */
    .text
    .globl as_if_dot2_avx512_loop
    .type as_if_dot2_avx512_loop, @function
    .p2align 4
as_if_dot2_avx512_loop:
    vpxord      %zmm0, %zmm0, %zmm0
    vpxord      %zmm1, %zmm1, %zmm1
    testq       %rcx, %rcx
    je          .Ldone
.Lloop:
    vmovups     (%rdi), %zmm2
    vmovups     (%rsi), %zmm3
    vmulps      %zmm3, %zmm2, %zmm4
    vmovaps     %zmm4, %zmm5
    vfmsub231ps %zmm3, %zmm2, %zmm5
    vaddps      %zmm4, %zmm0, %zmm6
    vsubps      %zmm0, %zmm6, %zmm7
    vsubps      %zmm7, %zmm6, %zmm8
    vsubps      %zmm8, %zmm0, %zmm8
    vsubps      %zmm7, %zmm4, %zmm7
    vaddps      %zmm7, %zmm8, %zmm7
    vaddps      %zmm7, %zmm5, %zmm5
    vaddps      %zmm5, %zmm1, %zmm1
    vmovaps     %zmm6, %zmm0
    addq        $64, %rdi
    addq        $64, %rsi
    subq        $1, %rcx
    jne         .Lloop
.Ldone:
    vmovups     %zmm0, (%rdx)
    vmovups     %zmm1, 64(%rdx)
    vzeroupper
    ret
    .size as_if_dot2_avx512_loop, .-as_if_dot2_avx512_loop
    .section .note.GNU-stack,"",@progbits
