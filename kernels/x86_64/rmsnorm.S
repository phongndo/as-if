/* Zen 5 AVX-512 32-lane canonical RMSNorm loops (Pass 1 & Pass 2).
 * Both loops are proved end-to-end from raw ELF .text bytes in AsIf/X86/RMSNorm.lean.
 *
 * Pass 1:
 *   void as_if_rmsnorm_sq32_loop(float *acc32, const float *x, size_t n_blocks)
 *     rdi = acc32 (128 B, 32 floats), rsi = x (128 * n_blocks B), rdx = n_blocks
 *     For each block t in 0..n_blocks-1 and lane k in 0..31:
 *       acc32[k] = fma(x[32*t + k], x[32*t + k], acc32[k])
 *
 * Pass 2:
 *   void as_if_rmsnorm_scale32_loop(float *out, const float *x, const float *w,
 *                                   size_t n_blocks, float inv_rms)
 *     rdi = out, rsi = x, rdx = w, rcx = n_blocks, xmm0 = inv_rms
 *     For each block t in 0..n_blocks-1 and lane k in 0..31:
 *       out[32*t + k] = (x[32*t + k] * inv_rms) * w[32*t + k]
 */

    .text
    .p2align 4
    .globl as_if_rmsnorm_sq32_loop
    .type as_if_rmsnorm_sq32_loop, @function
as_if_rmsnorm_sq32_loop:
    testq       %rdx, %rdx
    jz          .Lsq_done
    vmovups     (%rdi), %zmm0
    vmovups     64(%rdi), %zmm1
.Lsq_loop:
    vmovups     (%rsi), %zmm2
    vmovups     64(%rsi), %zmm3
    vfmadd231ps %zmm2, %zmm2, %zmm0
    vfmadd231ps %zmm3, %zmm3, %zmm1
    addq        $128, %rsi
    subq        $1, %rdx
    jnz         .Lsq_loop
    vmovups     %zmm0, (%rdi)
    vmovups     %zmm1, 64(%rdi)
    vzeroupper
.Lsq_done:
    ret
    .globl as_if_rmsnorm_sq32_loop_end
as_if_rmsnorm_sq32_loop_end:
    .size as_if_rmsnorm_sq32_loop, .-as_if_rmsnorm_sq32_loop

    .p2align 4
    .globl as_if_rmsnorm_scale32_loop
    .type as_if_rmsnorm_scale32_loop, @function
as_if_rmsnorm_scale32_loop:
    testq       %rcx, %rcx
    jz          .Lsc_done
    vbroadcastss %xmm0, %zmm4
.Lsc_loop:
    vmovups     (%rsi), %zmm0
    vmovups     64(%rsi), %zmm1
    vmulps      %zmm4, %zmm0, %zmm0
    vmulps      %zmm4, %zmm1, %zmm1
    vmulps      (%rdx), %zmm0, %zmm0
    vmulps      64(%rdx), %zmm1, %zmm1
    vmovups     %zmm0, (%rdi)
    vmovups     %zmm1, 64(%rdi)
    addq        $128, %rsi
    addq        $128, %rdx
    addq        $128, %rdi
    subq        $1, %rcx
    jnz         .Lsc_loop
    vzeroupper
.Lsc_done:
    ret
    .globl as_if_rmsnorm_scale32_loop_end
as_if_rmsnorm_scale32_loop_end:
    .size as_if_rmsnorm_scale32_loop, .-as_if_rmsnorm_scale32_loop

    .section .note.GNU-stack,"",@progbits
