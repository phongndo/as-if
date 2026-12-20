/* 16-wide AVX-512F Strictly-Unfused Deterministic Compensated SGD Parameter Update
 * (`as_if_comp_sgd16_avx512`, 12th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_comp_sgd16_avx512(float *w, float *c, const float *g, float neg_lr);
 *
 *   rdi = w (16 floats, updated in-place), rsi = c (16 floats, compensation in-place),
 *   rdx = g (16 floats, gradient), xmm0 = neg_lr (-learning_rate).
 *
 * Computes strictly unfused Knuth TwoSum compensated SGD per lane:
 *   delta = fmul32(neg_lr, g[k])
 *   y     = fadd32(delta, c[k])
 *   (w', e) = twoSum32(w[k], y)
 *   w[k] := w'; c[k] := e
 *
 * Prevents tiny-LR gradient vanishing (e.g., w = 1.0f, neg_lr * g = -2^-26 where
 * naive FP32 SGD stalls forever while compensated SGD preserves 100% of the residual).
 * Decoded from raw ELF bytes in `AsIf/X86/CompSGD.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/CompSGDNEON.lean`) and RISC-V RVV 1.0 VLA
 * (`AsIf/RISCV/CompSGDRVV.lean`).
 */
    .text
    .globl as_if_comp_sgd16_avx512
    .type as_if_comp_sgd16_avx512, @function
    .p2align 4
as_if_comp_sgd16_avx512:
    vbroadcastss %xmm0, %zmm7
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vmovups      (%rdx), %zmm2
    vmulps       %zmm2, %zmm7, %zmm2
    vaddps       %zmm1, %zmm2, %zmm2
    vaddps       %zmm2, %zmm0, %zmm3
    vsubps       %zmm0, %zmm3, %zmm4
    vsubps       %zmm4, %zmm3, %zmm5
    vsubps       %zmm5, %zmm0, %zmm0
    vsubps       %zmm4, %zmm2, %zmm2
    vaddps       %zmm2, %zmm0, %zmm0
    vmovups      %zmm3, (%rdi)
    vmovups      %zmm0, (%rsi)
    vzeroupper
    ret
    .globl as_if_comp_sgd16_avx512_end
as_if_comp_sgd16_avx512_end:
    .size as_if_comp_sgd16_avx512, .-as_if_comp_sgd16_avx512
    .section .note.GNU-stack,"",@progbits
