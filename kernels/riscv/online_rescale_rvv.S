/* RISC-V RVV 1.0 (RV64GCV) Vector-Length-Agnostic Power-of-Two Online
 * Softmax / FlashAttention Rescale-Add single-strip kernel.
 *
 * void as_if_online_rescale_rvv_step(float *acc, const float *tile, size_t n, float scale_pow2)
 *   LP64D: a0 = acc (in-place), a1 = tile, a2 = n, fa0 = scale_pow2 (exact 2^(-s)).
 *
 * For the vl <= min(n, VLMAX) that vsetvli returns, computes:
 *   acc[i] = fadd32(fmul32(acc[i], scale_pow2), tile[i])
 *
 * Separate vfmul.vv + vfadd.vv. AsIf/RISCV/OnlineRescaleRVV.lean relates each lane
 * to x86-64 VSCALEFPS + VADDPS and NEON FMUL + FADD under its range hypotheses.
 */
    .text
    .globl as_if_online_rescale_rvv_step
    .type as_if_online_rescale_rvv_step, @function
    .p2align 2
as_if_online_rescale_rvv_step:
    vsetvli  t0, a2, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vfmv.v.f v2, fa0
    vfmul.vv v0, v0, v2
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_online_rescale_rvv_step, .-as_if_online_rescale_rvv_step
    .section .note.GNU-stack,"",@progbits
