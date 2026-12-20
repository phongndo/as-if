/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Knuth's Exact TwoSum Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_eft_twosum_rvv_step(float *s_out, float *e_out, const float *a, const float *b, size_t n);
 *
 *   a0 = s_out (s = fl(a + b) for vl = min(n, vlmax))
 *   a1 = e_out (exact rounding error e for vl = min(n, vlmax))
 *   a2 = a
 *   a3 = b
 *   a4 = n     (active element count; holds for ALL VLEN >= 128!)
 *
 * Strictly non-reassociated Knuth TwoSum (`vfadd.vv` / `vfsub.vv`).
 * Decoded from raw ELF bytes in `AsIf/RISCV/EFT2SumRVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/EFT2Sum.lean`) and ARM64 NEON (`AsIf/AArch64/EFT2SumNEON.lean`).
 */
    .text
    .globl as_if_eft_twosum_rvv_step
    .type as_if_eft_twosum_rvv_step, @function
    .p2align 2
as_if_eft_twosum_rvv_step:
    vsetvli  t0, a4, e32, m1, ta, ma
    vle32.v  v0, (a2)
    vle32.v  v1, (a3)
    vfadd.vv v2, v0, v1
    vfsub.vv v3, v2, v0
    vfsub.vv v4, v2, v3
    vfsub.vv v0, v0, v4
    vfsub.vv v1, v1, v3
    vfadd.vv v0, v0, v1
    vse32.v  v2, (a0)
    vse32.v  v0, (a1)
    ret
    .size as_if_eft_twosum_rvv_step, .-as_if_eft_twosum_rvv_step
    .section .note.GNU-stack,"",@progbits
