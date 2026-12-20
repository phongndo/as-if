/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Ogita-Rump-Oishi Dot2
 * Compensated Multiply-Accumulate Step (`as_if_eft_comp_fma_rvv_step`, Pillar #34!).
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_eft_comp_fma_rvv_step(float *s_io, float *c_io, const float *a, const float *b, size_t n);
 *
 *   a0 = s_io (in-place primary accumulator s <- h for vl = min(n, vlmax))
 *   a1 = c_io (in-place error accumulator c <- c + (pi + sig) for vl = min(n, vlmax))
 *   a2 = a
 *   a3 = b
 *   a4 = n    (active element count; holds for ALL VLEN >= 128!)
 *
 * Decoded from raw ELF bytes in `AsIf/RISCV/EFTCompFMARVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/EFTCompFMA.lean`) and ARM64 NEON (`AsIf/AArch64/EFTCompFMANEON.lean`).
 */
    .text
    .globl as_if_eft_comp_fma_rvv_step
    .type as_if_eft_comp_fma_rvv_step, @function
    .p2align 2
as_if_eft_comp_fma_rvv_step:
    vsetvli    t0, a4, e32, m1, ta, ma
    vle32.v    v0, (a2)
    vle32.v    v1, (a3)
    vle32.v    v2, (a0)
    vle32.v    v3, (a1)
    vfmul.vv   v4, v0, v1
    vfsgnjn.vv v5, v4, v4
    vfmacc.vv  v5, v0, v1
    vfadd.vv   v0, v2, v4
    vfsub.vv   v1, v0, v2
    vfsub.vv   v6, v0, v1
    vfsub.vv   v2, v2, v6
    vfsub.vv   v4, v4, v1
    vfadd.vv   v2, v2, v4
    vfadd.vv   v5, v5, v2
    vfadd.vv   v3, v3, v5
    vse32.v    v0, (a0)
    vse32.v    v3, (a1)
    ret
    .size as_if_eft_comp_fma_rvv_step, .-as_if_eft_comp_fma_rvv_step
    .section .note.GNU-stack,"",@progbits
