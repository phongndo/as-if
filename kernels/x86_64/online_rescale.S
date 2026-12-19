/* AVX-512 exact power-of-two online softmax / FlashAttention accumulator merge.
 *
 * SysV AMD64 ABI:
 *   void as_if_online_rescale_add16(float *acc, const float *tile, float neg_delta);
 *     rdi  = float *acc        (16 lanes, 64 bytes, updated in place)
 *     rsi  = const float *tile (16 lanes, 64 bytes)
 *     xmm0 = float neg_delta   (negative integer exponent shift -s, s >= 0)
 *
 * Computes for each lane i in 0..15:
 *   acc[i] = fadd(scalef(acc[i], neg_delta), tile[i])
 *
 * Uses hardware VSCALEFPS (0-ULP exact exponent shift when normal; zero exp() call).
 * Decoded and proved bit-exact against 2-pass global accumulation in
 * AsIf/X86/OnlineRescale.lean + AsIf/Optimizations/OnlineSoftmax.lean.
 */
    .text
    .p2align 4
    .globl as_if_online_rescale_add16
    .type as_if_online_rescale_add16, @function
as_if_online_rescale_add16:
    vbroadcastss %xmm0, %zmm2
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vscalefps    %zmm2, %zmm0, %zmm0
    vaddps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_online_rescale_add16_end
as_if_online_rescale_add16_end:
    .size as_if_online_rescale_add16, as_if_online_rescale_add16_end - as_if_online_rescale_add16
    .section .note.GNU-stack,"",@progbits
