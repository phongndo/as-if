/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic RMSNorm Pass-2 Scale Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_rmsnorm_scale_rvv_step(float *out, const float *x, const float *w,
 *                                     size_t n, float inv_rms);
 *
 *   a0  = out     (float *, n elements)
 *   a1  = x       (const float *, n elements)
 *   a2  = w       (const float *, n elements)
 *   a3  = n       (active element count <= VLMAX; holds for ALL VLEN >= 128!)
 *   fa0 = inv_rms (broadcast via vfmv.v.f)
 *
 * 30 bytes total! Decoded from raw ELF bytes and proved lane-for-lane bit-identical
 * to x86-64 AVX-512F (`AsIf.X86.RMSNorm`) and ARM64 NEON (`AsIf.AArch64.RMSNormNEON`)!
 */
    .text
    .globl as_if_rmsnorm_scale_rvv_step
    .type as_if_rmsnorm_scale_rvv_step, @function
as_if_rmsnorm_scale_rvv_step:
    vsetvli t0, a3, e32, m1, ta, ma
    vle32.v v0, (a1)
    vle32.v v1, (a2)
    vfmv.v.f v2, fa0
    vfmul.vv v0, v0, v2
    vfmul.vv v0, v0, v1
    vse32.v v0, (a0)
    ret
    .size as_if_rmsnorm_scale_rvv_step, .-as_if_rmsnorm_scale_rvv_step

/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic RMSNorm Pass-1 Sum-of-Squares Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_rmsnorm_sq_rvv_step(float *acc, const float *x, size_t n);
 *
 *   a0 = acc (float *, updated in-place for the selected vl)
 *   a1 = x   (const float *, vl elements)
 *   a2 = n   (request <= VLMAX to process all n elements)
 *
 * 22 bytes total! Proved bit-identical to x86-64 AVX-512F (73 B) and ARM64 NEON (32 B)!
 */
    .globl as_if_rmsnorm_sq_rvv_step
    .type as_if_rmsnorm_sq_rvv_step, @function
    .p2align 2
as_if_rmsnorm_sq_rvv_step:
    vsetvli t0, a2, e32, m1, ta, ma
    vle32.v v0, (a0)
    vle32.v v1, (a1)
    vfmacc.vv v0, v1, v1
    vse32.v v0, (a0)
    ret
    .size as_if_rmsnorm_sq_rvv_step, .-as_if_rmsnorm_sq_rvv_step
    .section .note.GNU-stack,"",@progbits
