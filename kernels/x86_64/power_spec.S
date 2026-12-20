/* 16-wide AVX-512F Strictly-Unfused Complex Power Spectrum (`as_if_power_spec16_avx512`).
 *
 * Signature (System V AMD64 ABI):
 *   void as_if_power_spec16_avx512(float *out, const float *re, const float *im);
 *
 *   rdi = out, rsi = re, rdx = im
 *   out[i] = re[i] * re[i] + im[i] * im[i]
 *
 * Strictly unfused (`vmulps` + `vmulps` + `vaddps`) so 90-degree rotation / swap symmetry
 * (`|re + i*im|^2 == |im + i*re|^2`) holds bit-for-bit (whereas FMA contraction `fmaf(re, re, im*im)`
 * breaks swap symmetry at `re = 0x3f800b52, im = 0x3f800000`: `0x40000b53` vs `0x40000b52`!).
 */
    .text
    .globl as_if_power_spec16_avx512
    .type as_if_power_spec16_avx512, @function
    .p2align 4
as_if_power_spec16_avx512:
    vmovups (%rsi), %zmm0
    vmovups (%rdx), %zmm1
    vmulps  %zmm0, %zmm0, %zmm0
    vmulps  %zmm1, %zmm1, %zmm1
    vaddps  %zmm1, %zmm0, %zmm0
    vmovups %zmm0, (%rdi)
    vzeroupper
    ret
    .globl as_if_power_spec16_avx512_end
as_if_power_spec16_avx512_end:
    .size as_if_power_spec16_avx512, .-as_if_power_spec16_avx512
    .section .note.GNU-stack,"",@progbits
