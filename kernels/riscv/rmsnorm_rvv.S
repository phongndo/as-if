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
