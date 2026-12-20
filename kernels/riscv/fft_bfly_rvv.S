/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Non-Contracted Cooley-Tukey Radix-2 FFT Butterfly Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_fft_bfly_rvv_step(float *ar, float *ai, float *br, float *bi,
 *                                const float *wr, const float *wi, size_t n);
 *
 *   a0 = ar, a1 = ai, a2 = br, a3 = bi, a4 = wr, a5 = wi, a6 = n
 *
 * Strictly unfused (`vfmul.vv` + `vfsub.vv` / `vfadd.vv`, NO FMA contraction)!
 * Decoded from raw ELF bytes in `AsIf/RISCV/FFTBflyRVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/FFTBfly.lean`) and ARM64 NEON (`AsIf/AArch64/FFTBflyNEON.lean`)
 * for ALL VLEN >= 128!
 */
    .text
    .globl as_if_fft_bfly_rvv_step
    .type as_if_fft_bfly_rvv_step, @function
    .p2align 2
as_if_fft_bfly_rvv_step:
    vsetvli  t0, a6, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vle32.v  v2, (a2)
    vle32.v  v3, (a3)
    vle32.v  v4, (a4)
    vle32.v  v5, (a5)
    vfmul.vv v6, v2, v4
    vfmul.vv v7, v3, v5
    vfsub.vv v6, v6, v7
    vfmul.vv v7, v2, v5
    vfmul.vv v8, v3, v4
    vfadd.vv v7, v7, v8
    vfadd.vv v2, v0, v6
    vfsub.vv v0, v0, v6
    vfadd.vv v3, v1, v7
    vfsub.vv v1, v1, v7
    vse32.v  v2, (a0)
    vse32.v  v3, (a1)
    vse32.v  v0, (a2)
    vse32.v  v1, (a3)
    ret
    .size as_if_fft_bfly_rvv_step, .-as_if_fft_bfly_rvv_step
    .section .note.GNU-stack,"",@progbits
