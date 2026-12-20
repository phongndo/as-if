/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Hardware-FMA Compensated Dot2.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_rvv_dot2_step(const float *a, const float *b,
 *                            float *sum_io, float *err_io, size_t n);
 *
 *   a0 = a       (const float *, n elements)
 *   a1 = b       (const float *, n elements)
 *   a2 = sum_io  (float *, n elements: in-place s -> sNew)
 *   a3 = err_io  (float *, n elements: in-place c -> cNew)
 *   a4 = n       (active element count <= VLMAX; holds for ALL VLEN >= 128!)
 *
 * Exact Ogita-Rump-Oishi (2005) Dot2 step: hardware FMA TwoProd (`vfmul.vv` +
 * `vfsgnjn.vv` + `vfmacc.vv`) + Knuth TwoSum (`vfadd.vv` + 4x `vfsub.vv` + `vfadd.vv`).
 * Decoded from raw ELF bytes and proved lane-for-lane bit-identical to both
 * x86-64 AVX-512F (132 B) and ARM64 NEON (88 B) in `AsIf/RISCV/EFTDot2RVV.lean`!
 */
    .text
    .globl as_if_rvv_dot2_step
    .type as_if_rvv_dot2_step, @function
as_if_rvv_dot2_step:
    vsetvli t0, a4, e32, m1, ta, ma
    vle32.v v0, (a2)
    vle32.v v1, (a3)
    vle32.v v2, (a0)
    vle32.v v3, (a1)
    vfmul.vv v4, v2, v3
    vfsgnjn.vv v5, v4, v4
    vfmacc.vv v5, v2, v3
    vfadd.vv v6, v0, v4
    vfsub.vv v7, v6, v0
    vfsub.vv v8, v6, v7
    vfsub.vv v8, v0, v8
    vfsub.vv v7, v4, v7
    vfadd.vv v7, v8, v7
    vfadd.vv v5, v5, v7
    vfadd.vv v1, v1, v5
    vse32.v v6, (a2)
    vse32.v v1, (a3)
    ret
    .size as_if_rvv_dot2_step, .-as_if_rvv_dot2_step
