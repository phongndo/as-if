/* RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic LayerNorm
 * Pass-1 (Sum) & Pass-2 (Centered Variance) single-strip kernels.
 *
 * 1. void as_if_layernorm_sum_rvv_step(float *acc, const float *x, size_t n)
 *    LP64D: a0 = acc, a1 = x, a2 = n.
 *    For the vl <= min(n, VLMAX) that vsetvli returns: acc[i] = fadd32(acc[i], x[i]).
 *
 * 2. void as_if_layernorm_var_rvv_step(float *acc, const float *x, size_t n, float mu)
 *    LP64D: a0 = acc, a1 = x, a2 = n, fa0 = mu.
 *    For the vl <= min(n, VLMAX) that vsetvli returns: d = fsub32(x[i], mu); acc[i] = fma32(d, d, acc[i]).
 *
 * Byte proof for any VLEN >= 128: AsIf/RISCV/LayerNormRVV.lean. Lane equality with
 * the AVX-512 and NEON kernels assumes finite operands and
 * intermediates (docs/cross-audit.md).
 */
    .text
    .globl as_if_layernorm_sum_rvv_step
    .type as_if_layernorm_sum_rvv_step, @function
    .p2align 2
as_if_layernorm_sum_rvv_step:
    vsetvli t0, a2, e32, m1, ta, ma
    vle32.v v0, (a0)
    vle32.v v1, (a1)
    vfadd.vv v0, v0, v1
    vse32.v v0, (a0)
    ret
    .size as_if_layernorm_sum_rvv_step, .-as_if_layernorm_sum_rvv_step

    .globl as_if_layernorm_var_rvv_step
    .type as_if_layernorm_var_rvv_step, @function
    .p2align 2
as_if_layernorm_var_rvv_step:
    vsetvli t0, a2, e32, m1, ta, ma
    vle32.v v0, (a0)
    vle32.v v1, (a1)
    vfmv.v.f v2, fa0
    vfsub.vv v1, v1, v2
    vfmacc.vv v0, v1, v1
    vse32.v v0, (a0)
    ret
    .size as_if_layernorm_var_rvv_step, .-as_if_layernorm_var_rvv_step
    .section .note.GNU-stack,"",@progbits
