/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Hardware-FMA TwoProd Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_eft_twoprod_rvv_step(float *p_out, float *e_out, const float *a, const float *b, size_t n);
 *
 *   a0 = p_out (p = fl(a * b) for vl = min(n, vlmax))
 *   a1 = e_out (exact rounding error e = fma(a, b, -p) for vl = min(n, vlmax))
 *   a2 = a
 *   a3 = b
 *   a4 = n     (active element count; holds for ALL VLEN >= 128!)
 *
 * Decoded from raw ELF bytes in `AsIf/RISCV/EFT2ProdRVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/EFT2Prod.lean`) and ARM64 NEON (`AsIf/AArch64/EFT2ProdNEON.lean`).
 */
    .text
    .globl as_if_eft_twoprod_rvv_step
    .type as_if_eft_twoprod_rvv_step, @function
    .p2align 2
as_if_eft_twoprod_rvv_step:
    vsetvli    t0, a4, e32, m1, ta, ma
    vle32.v    v0, (a2)
    vle32.v    v1, (a3)
    vfmul.vv   v2, v0, v1
    vfsgnjn.vv v3, v2, v2
    vfmacc.vv  v3, v0, v1
    vse32.v    v2, (a0)
    vse32.v    v3, (a1)
    ret
    .size as_if_eft_twoprod_rvv_step, .-as_if_eft_twoprod_rvv_step
    .section .note.GNU-stack,"",@progbits
