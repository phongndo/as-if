/* RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Non-Contracted RoPE Complex Rotation Step.
 *
 * Signature (RISC-V LP64D ABI):
 *   void as_if_rope_rvv_step(float *x0, float *x1, const float *c, const float *s, size_t n);
 *
 *   a0 = x0 (updated in-place: y0 = (x0 * c) - (x1 * s) for vl = min(n, vlmax))
 *   a1 = x1 (updated in-place: y1 = (x0 * s) + (x1 * c) for vl = min(n, vlmax))
 *   a2 = c  (cosine table)
 *   a3 = s  (sine table)
 *   a4 = n  (active pair count; holds for ALL VLEN >= 128!)
 *
 * Strictly unfused (`vfmul.vv` + `vfsub.vv` / `vfadd.vv`, NO FMA contraction)!
 * Decoded from raw ELF bytes in `AsIf/RISCV/RoPERVV.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/RoPE.lean`) and ARM64 NEON (`AsIf/AArch64/RoPENEON.lean`).
 */
    .text
    .globl as_if_rope_rvv_step
    .type as_if_rope_rvv_step, @function
    .p2align 2
as_if_rope_rvv_step:
    vsetvli  t0, a4, e32, m1, ta, ma
    vle32.v  v0, (a0)
    vle32.v  v1, (a1)
    vle32.v  v2, (a2)
    vle32.v  v3, (a3)
    vfmul.vv v4, v0, v2
    vfmul.vv v5, v1, v3
    vfsub.vv v4, v4, v5
    vfmul.vv v5, v0, v3
    vfmul.vv v6, v1, v2
    vfadd.vv v5, v5, v6
    vse32.v  v4, (a0)
    vse32.v  v5, (a1)
    ret
    .size as_if_rope_rvv_step, .-as_if_rope_rvv_step
    .section .note.GNU-stack,"",@progbits
