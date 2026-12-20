/* Bit-exact ARM64 NEON Strictly-Unfused Triangular Solve / Cholesky Row-Update Loop
 * (`as_if_trsm_update_neon_loop`, 11th Complete 3-ISA Raw-ELF Equivalence Pillar!).
 *
 * Signature (AAPCS64):
 *   void as_if_trsm_update_neon_loop(float *a, const float *b, size_t n_blocks, float scale);
 *
 *   x0 = a (in-place, 4*n_blocks floats), x1 = b, x2 = n_blocks, s0 = scale.
 *   Uses only caller-saved v0..v2 (preserves all AAPCS64 v8..v15 and x19..x29).
 *
 * Computes strictly unfused (NO FMA contraction):
 *   a[k] = fsub32(a[k], fmul32(scale, b[k]))
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_trsm_update_neon_loop
    .p2align 2
_as_if_trsm_update_neon_loop:
#else
    .text
    .globl as_if_trsm_update_neon_loop
    .type as_if_trsm_update_neon_loop, @function
    .p2align 2
as_if_trsm_update_neon_loop:
#endif
    cbz     x2, .Ltrsm_done
    dup     v2.4s, v0.s[0]
.Ltrsm_loop:
    ldr     q0, [x0]
    ldr     q1, [x1], #16
    fmul    v1.4s, v2.4s, v1.4s
    fsub    v0.4s, v0.4s, v1.4s
    str     q0, [x0], #16
    subs    x2, x2, #1
    b.ne    .Ltrsm_loop
.Ltrsm_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_trsm_update_neon_loop_end
_as_if_trsm_update_neon_loop_end:
#else
    .globl as_if_trsm_update_neon_loop_end
as_if_trsm_update_neon_loop_end:
    .size as_if_trsm_update_neon_loop, .-as_if_trsm_update_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
