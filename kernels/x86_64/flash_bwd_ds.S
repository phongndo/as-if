/* 16-wide AVX-512F FlashAttention-2 Backward dS Gradient Kernel (`as_if_flash_bwd_ds16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_flash_bwd_ds16_avx512(float *ds, const float *p, const float *dp, float di);
 *
 *   rdi  = ds (16 floats, softmax score gradient: ds[j] = p[j] * (dp[j] - di))
 *   rsi  = p  (16 floats, attention probabilities P_ij)
 *   rdx  = dp (16 floats, upstream value-dot gradient dP_ij = dO_i . V_j)
 *   xmm0 = di (scalar row dot product D_i = sum_k dO_ik * O_ik)
 *
 * Strictly unfused (`vsubps` -> `vmulps`), preserving exact softmax shift-invariance
 * (`dp[j] == di => ds[j] == +0.0f`) and refuting distributive FMA `fmaf(p, dp, -(p*di))`.
 * Decoded from raw ELF bytes in `AsIf/X86/FlashBwdDS.lean` and proved bit-identical to
 * ARM64 NEON (`AsIf/AArch64/FlashBwdDSNEON.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/FlashBwdDSRVV.lean`).
 */
    .text
    .globl as_if_flash_bwd_ds16_avx512
    .type as_if_flash_bwd_ds16_avx512, @function
    .p2align 4
as_if_flash_bwd_ds16_avx512:
    vbroadcastss %xmm0, %zmm2
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vsubps       %zmm2, %zmm1, %zmm1
    vmulps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_flash_bwd_ds16_avx512_end
as_if_flash_bwd_ds16_avx512_end:
    .size as_if_flash_bwd_ds16_avx512, .-as_if_flash_bwd_ds16_avx512
    .section .note.GNU-stack,"",@progbits
