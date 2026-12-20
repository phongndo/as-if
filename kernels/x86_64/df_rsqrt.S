/* 16-wide AVX-512F Pure-FP32 48-Bit Double-Float Scaled Reciprocal Square Root
 * (`as_if_df_rsqrt16_avx512`, 39th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_df_rsqrt16_avx512(float *xh_io, float *xl_io, float scale);
 *
 *   rdi = xh_io (in/out), rsi = xl_io (in/out), xmm0 = scale (1.0f for 1/sqrt(x)).
 *
 * Exact 11-FP-op hardware-FMA Karp-Markstein `scale / sqrt(xh, xl)` (ZERO approx rsqrt!):
 *   sc = broadcast(scale)
 *   s0 = sqrt(xh)
 *   r0 = fnmadd(s0, s0, xh);  r1 = r0 + xl;  s1 = r1 / (s0 + s0)
 *   q1 = sc / s0
 *   t0 = fnmadd(q1, s0, sc);  t1 = fnmadd(q1, s1, t0);  q2 = t1 / s0
 *   rh = q1 + q2;  rl = q2 - (rh - q1)
 */
    .text
    .globl as_if_df_rsqrt16_avx512
    .type as_if_df_rsqrt16_avx512, @function
    .p2align 4
as_if_df_rsqrt16_avx512:
    vbroadcastss %xmm0, %zmm4
    vmovups      (%rdi), %zmm0
    vmovups      (%rsi), %zmm1
    vsqrtps      %zmm0, %zmm2
    vfnmadd231ps %zmm2, %zmm2, %zmm0
    vaddps       %zmm1, %zmm0, %zmm0
    vaddps       %zmm2, %zmm2, %zmm3
    vdivps       %zmm3, %zmm0, %zmm3
    vdivps       %zmm2, %zmm4, %zmm5
    vfnmadd231ps %zmm2, %zmm5, %zmm4
    vfnmadd231ps %zmm3, %zmm5, %zmm4
    vdivps       %zmm2, %zmm4, %zmm3
    vaddps       %zmm3, %zmm5, %zmm0
    vsubps       %zmm5, %zmm0, %zmm1
    vsubps       %zmm1, %zmm3, %zmm1
    vmovups      %zmm0, (%rdi)
    vmovups      %zmm1, (%rsi)
    vzeroupper
    ret
    .globl as_if_df_rsqrt16_avx512_end
as_if_df_rsqrt16_avx512_end:
    .size as_if_df_rsqrt16_avx512, .-as_if_df_rsqrt16_avx512
    .section .note.GNU-stack,"",@progbits
