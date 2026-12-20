/* 4-wide ARM64 NEON Pure-FP32 Double-Float Addition (`as_if_df_add_neon_loop`, Pillar #35!).
 *
 * Signature (AAPCS64):
 *   void as_if_df_add_neon_loop(float *sh_io, float *sl_io, const float *yh, const float *yl, size_t n_vec4);
 *
 *   x0 = sh_io  (4*n_vec4 floats, in-place high part: xh -> sh)
 *   x1 = sl_io  (4*n_vec4 floats, in-place low part:  xl -> sl)
 *   x2 = yh     (4*n_vec4 floats)
 *   x3 = yl     (4*n_vec4 floats)
 *   x4 = n_vec4 (number of 4-float NEON vectors)
 *
 * Uses only caller-saved v0..v6 (preserves AAPCS64 v8..v15 and x19..x29).
 * Decoded from raw bytes in `AsIf/AArch64/DFAddNEON.lean` and proved bit-identical to
 * x86-64 AVX-512F (`AsIf/X86/DFAdd.lean`) and RISC-V RVV 1.0 (`AsIf/RISCV/DFAddRVV.lean`).
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_df_add_neon_loop
    .p2align 2
_as_if_df_add_neon_loop:
#else
    .text
    .globl as_if_df_add_neon_loop
    .type as_if_df_add_neon_loop, @function
    .p2align 2
as_if_df_add_neon_loop:
#endif
    cbz  x4, .Ldfadd_done
.Ldfadd_loop:
    ldr  q0, [x0]
    ldr  q1, [x1]
    ldr  q2, [x2], #16
    ldr  q3, [x3], #16
    fadd v4.4s, v0.4s, v2.4s
    fsub v5.4s, v4.4s, v0.4s
    fsub v6.4s, v4.4s, v5.4s
    fsub v0.4s, v0.4s, v6.4s
    fsub v2.4s, v2.4s, v5.4s
    fadd v0.4s, v0.4s, v2.4s
    fadd v1.4s, v1.4s, v3.4s
    fadd v0.4s, v0.4s, v1.4s
    fadd v1.4s, v4.4s, v0.4s
    fsub v2.4s, v1.4s, v4.4s
    fsub v0.4s, v0.4s, v2.4s
    str  q1, [x0], #16
    str  q0, [x1], #16
    subs x4, x4, #1
    b.ne .Ldfadd_loop
.Ldfadd_done:
    ret
#if defined(__APPLE__)
    .globl _as_if_df_add_neon_loop_end
_as_if_df_add_neon_loop_end:
#else
    .globl as_if_df_add_neon_loop_end
as_if_df_add_neon_loop_end:
    .size as_if_df_add_neon_loop, .-as_if_df_add_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
