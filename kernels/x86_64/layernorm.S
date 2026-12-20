/* Zen 5 AVX-512 32-lane canonical LayerNorm loops (Pass 1 Sum & Pass 2 Centered Var).
 * Both loops are proved end-to-end from raw ELF .text bytes in AsIf/X86/LayerNorm.lean.
 *
 * Pass 1:
 *   void as_if_layernorm_sum32_loop(float *acc32, const float *x, size_t n_blocks)
 *     rdi = acc32 (128 B, 32 floats), rsi = x (128 * n_blocks B), rdx = n_blocks
 *     For each block t in 0..n_blocks-1 and lane k in 0..31:
 *       acc32[k] = acc32[k] + x[32*t + k]
 *
 * Pass 2:
 *   void as_if_layernorm_var32_loop(float *acc32, const float *x, size_t n_blocks, float mu)
 *     rdi = acc32 (128 B, 32 floats), rsi = x (128 * n_blocks B), rdx = n_blocks, xmm0 = mu
 *     For each block t in 0..n_blocks-1 and lane k in 0..31:
 *       d = x[32*t + k] - mu
 *       acc32[k] = fma(d, d, acc32[k])
 */

    .text
    .p2align 4
    .globl as_if_layernorm_sum32_loop
    .type as_if_layernorm_sum32_loop, @function
as_if_layernorm_sum32_loop:
    testq       %rdx, %rdx
    jz          .Lln_sum_done
    vmovups     (%rdi), %zmm0
    vmovups     64(%rdi), %zmm1
.Lln_sum_loop:
    vaddps      (%rsi), %zmm0, %zmm0
    vaddps      64(%rsi), %zmm1, %zmm1
    addq        $128, %rsi
    subq        $1, %rdx
    jnz         .Lln_sum_loop
    vmovups     %zmm0, (%rdi)
    vmovups     %zmm1, 64(%rdi)
    vzeroupper
.Lln_sum_done:
    ret
    .globl as_if_layernorm_sum32_loop_end
as_if_layernorm_sum32_loop_end:
    .size as_if_layernorm_sum32_loop, .-as_if_layernorm_sum32_loop

    .p2align 4
    .globl as_if_layernorm_var32_loop
    .type as_if_layernorm_var32_loop, @function
as_if_layernorm_var32_loop:
    testq       %rdx, %rdx
    jz          .Lln_var_done
    vbroadcastss %xmm0, %zmm4
    vmovups     (%rdi), %zmm0
    vmovups     64(%rdi), %zmm1
.Lln_var_loop:
    vmovups     (%rsi), %zmm2
    vmovups     64(%rsi), %zmm3
    vsubps      %zmm4, %zmm2, %zmm2
    vsubps      %zmm4, %zmm3, %zmm3
    vfmadd231ps %zmm2, %zmm2, %zmm0
    vfmadd231ps %zmm3, %zmm3, %zmm1
    addq        $128, %rsi
    subq        $1, %rdx
    jnz         .Lln_var_loop
    vmovups     %zmm0, (%rdi)
    vmovups     %zmm1, 64(%rdi)
    vzeroupper
.Lln_var_done:
    ret
    .globl as_if_layernorm_var32_loop_end
as_if_layernorm_var32_loop_end:
    .size as_if_layernorm_var32_loop, .-as_if_layernorm_var32_loop

    .section .note.GNU-stack,"",@progbits
