/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Strictly-Unfused Complex Power Spectrum.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_power_spec_rvv_step(float *out, const float *re, const float *im, size_t n);
 *
 *   a0 = out, a1 = re, a2 = im, a3 = n
 */
    .text
    .globl as_if_power_spec_rvv_step
    .type as_if_power_spec_rvv_step, @function
    .p2align 2
as_if_power_spec_rvv_step:
    vsetvli  t0, a3, e32, m1, ta, ma
    vle32.v  v0, (a1)
    vle32.v  v1, (a2)
    vfmul.vv v0, v0, v0
    vfmul.vv v1, v1, v1
    vfadd.vv v0, v0, v1
    vse32.v  v0, (a0)
    ret
    .size as_if_power_spec_rvv_step, .-as_if_power_spec_rvv_step
    .section .note.GNU-stack,"",@progbits
