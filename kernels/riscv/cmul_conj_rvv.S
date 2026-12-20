/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Non-Contracted Complex Conjugate Multiply Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_cmul_conj_rvv_step(float *ar, float *ai, const float *br, const float *bi, size_t n);
 *
 *   a0 = ar, a1 = ai, a2 = br, a3 = bi, a4 = n
 *
 * Strictly unfused (`vfmul.vv` + `vfadd.vv` / `vfsub.vv`, NO FMA contraction!).
 * Decoded from raw ELF bytes in `AsIf/RISCV/CMulConjRVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/CMulConj.lean`) and ARM64 NEON (`AsIf/AArch64/CMulConjNEON.lean`)
 * for ALL VLEN >= 128!
 */
    .text
    .globl as_if_cmul_conj_rvv_step
    .type as_if_cmul_conj_rvv_step, @function
    .p2align 2
as_if_cmul_conj_rvv_step:
    vsetvli  t0, a4, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vle32.v  v2, (a2)
    vle32.v  v3, (a3)
    vfmul.vv v4, v0, v2
    vfmul.vv v5, v1, v3
    vfadd.vv v4, v4, v5
    vfmul.vv v5, v1, v2
    vfmul.vv v6, v0, v3
    vfsub.vv v5, v5, v6
    vse32.v  v4, (a0)
    vse32.v  v5, (a1)
    ret
    .size as_if_cmul_conj_rvv_step, .-as_if_cmul_conj_rvv_step
    .section .note.GNU-stack,"",@progbits
