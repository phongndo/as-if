/* 4-wide ARM64 NEON Non-Contracted Complex Conjugate Multiply Loop (`as_if_cmul_conj_neon_loop`).
 *
 * Signature (AAPCS64):
 *   void as_if_cmul_conj_neon_loop(float *ar, float *ai, const float *br, const float *bi,
 *                                  size_t n_vec4);
 *
 *   x0 = ar, x1 = ai, x2 = br, x3 = bi, x4 = n_vec4
 *
 * Strictly unfused (`fmul` + `fadd` / `fsub`, NO FMA contraction!), preserving exact
 * Hermitian self-product realness Im(z * conj(z)) == +0.0f.
 * Decoded from raw bytes in `AsIf/AArch64/CMulConjNEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/CMulConj.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/CMulConjRVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_cmul_conj_neon_loop
    .p2align 2
_as_if_cmul_conj_neon_loop:
#else
    .text
    .globl as_if_cmul_conj_neon_loop
    .type as_if_cmul_conj_neon_loop, @function
    .p2align 2
as_if_cmul_conj_neon_loop:
#endif
    cbz  x4, .Lcmul_done
.Lcmul_loop:
    ldr  q0, [x0]
    ldr  q1, [x1]
    ldr  q2, [x2], #16
    ldr  q3, [x3], #16
    fmul v4.4s, v0.4s, v2.4s
    fmul v5.4s, v1.4s, v3.4s
    fadd v4.4s, v4.4s, v5.4s
    fmul v5.4s, v1.4s, v2.4s
    fmul v6.4s, v0.4s, v3.4s
    fsub v5.4s, v5.4s, v6.4s
    str  q4, [x0], #16
    str  q5, [x1], #16
    subs x4, x4, #1
    b.ne .Lcmul_loop
.Lcmul_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_cmul_conj_neon_loop_end
_as_if_cmul_conj_neon_loop_end:
#else
    .globl as_if_cmul_conj_neon_loop_end
as_if_cmul_conj_neon_loop_end:
    .size as_if_cmul_conj_neon_loop, .-as_if_cmul_conj_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
