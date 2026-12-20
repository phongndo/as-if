/* Bit-exact ARM64 NEON LayerNorm Pass-1 (Sum) & Pass-2 (Centered Variance) loops.
 *
 * 1. void as_if_layernorm_sum_neon_loop(float acc[4], const float *x, size_t n_blocks)
 *    AAPCS64: x0 = acc (4 floats), x1 = x (4*n_blocks floats), x2 = n_blocks.
 *    Computes acc[i] = fadd32(acc[i], x[4*t + i]) for t = 0..n_blocks-1.
 *
 * 2. void as_if_layernorm_var_neon_loop(float acc[4], const float *x, size_t n_blocks, float mu)
 *    AAPCS64: x0 = acc (4 floats), x1 = x (4*n_blocks floats), x2 = n_blocks, s0 = mu.
 *    Computes d = fsub32(x[4*t + i], mu); acc[i] = fma32(d, d, acc[i]) for t = 0..n_blocks-1.
 *
 * Every byte is formally decoded and proved in AsIf/AArch64/LayerNormNEON.lean
 * to match x86-64 AVX-512F (AsIf/X86/LayerNorm.lean) and RISC-V RVV 1.0
 * (AsIf/RISCV/LayerNormRVV.lean) bit-for-bit on all finite binary32 inputs.
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_layernorm_sum_neon_loop
    .p2align 2
_as_if_layernorm_sum_neon_loop:
#else
    .text
    .globl as_if_layernorm_sum_neon_loop
    .type as_if_layernorm_sum_neon_loop, @function
    .p2align 2
as_if_layernorm_sum_neon_loop:
#endif
    cbz     x2, .Lln_sum_done
    ldr     q0, [x0]
.Lln_sum_loop:
    ldr     q1, [x1], #16
    fadd    v0.4s, v0.4s, v1.4s
    subs    x2, x2, #1
    b.ne    .Lln_sum_loop
    str     q0, [x0]
.Lln_sum_done:
    ret
#if !defined(__APPLE__)
    .size as_if_layernorm_sum_neon_loop, .-as_if_layernorm_sum_neon_loop
#endif

#if defined(__APPLE__)
    .globl _as_if_layernorm_var_neon_loop
    .p2align 2
_as_if_layernorm_var_neon_loop:
#else
    .globl as_if_layernorm_var_neon_loop
    .type as_if_layernorm_var_neon_loop, @function
    .p2align 2
as_if_layernorm_var_neon_loop:
#endif
    cbz     x2, .Lln_var_done
    dup     v3.4s, v0.s[0]
    ldr     q0, [x0]
.Lln_var_loop:
    ldr     q1, [x1], #16
    fsub    v1.4s, v1.4s, v3.4s
    fmla    v0.4s, v1.4s, v1.4s
    subs    x2, x2, #1
    b.ne    .Lln_var_loop
    str     q0, [x0]
.Lln_var_done:
    ret
#if !defined(__APPLE__)
    .size as_if_layernorm_var_neon_loop, .-as_if_layernorm_var_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
