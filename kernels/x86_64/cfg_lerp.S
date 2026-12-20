/* 16-wide AVX-512F Strictly-Unfused Deterministic Diffusion CFG / Exact Lerp
 * (`as_if_cfg_lerp16_avx512`, 20th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_cfg_lerp16_avx512(float *dst, const float *uncond, const float *cond,
 *                                float w);
 *
 *   rdi = dst, rsi = uncond (u), rdx = cond (c), xmm0 = guidance scale (w).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   dst[k] = fadd32(u[k], fmul32(w, fsub32(c[k], u[k])))
 *
 * Preserves exact endpoint identity (`c = u -> dst = u`, unlike `(1-w)*u + w*c`)
 * and eliminates cross-ISA FMA divergence (`fmadd(w, c-u, u)` vs unfused).
 */
    .text
    .globl as_if_cfg_lerp16_avx512
    .type as_if_cfg_lerp16_avx512, @function
    .p2align 4
as_if_cfg_lerp16_avx512:
    vbroadcastss %xmm0, %zmm2
    vmovups      (%rsi), %zmm0
    vmovups      (%rdx), %zmm1
    vsubps       %zmm0, %zmm1, %zmm1
    vmulps       %zmm1, %zmm2, %zmm1
    vaddps       %zmm1, %zmm0, %zmm0
    vmovups      %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_cfg_lerp16_avx512_end
as_if_cfg_lerp16_avx512_end:
    .size as_if_cfg_lerp16_avx512, .-as_if_cfg_lerp16_avx512
    .section .note.GNU-stack,"",@progbits
