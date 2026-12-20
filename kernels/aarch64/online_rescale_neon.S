/* Bit-exact ARM64 NEON Power-of-Two Online Softmax / FlashAttention Rescale-Add.
 *
 * void as_if_online_rescale_neon_loop(float *acc, const float *tile, size_t n_vec4, float scale_pow2)
 *   AAPCS64: x0 = acc (in-place, 4*n_vec4 floats), x1 = tile (4*n_vec4 floats),
 *            x2 = n_vec4, s0 = scale_pow2 (exact normal binary32 2^(-s), 0 <= s <= 126).
 *
 * Computes for each lane i in [0, 4*n_vec4):
 *   acc[i] = fadd32(fmul32(acc[i], scale_pow2), tile[i])
 *
 * Strictly UNFUSED fmul + fadd (never fmla!) so that for every normal power-of-two
 * scale_pow2 = 2^(-s) keeping acc[i] normal, every lane is bit-for-bit identical to
 * x86-64 AVX-512F VSCALEFPS + VADDPS (AsIf.X86.OnlineRescale), RISC-V RVV 1.0
 * VFMUL.VV + VFADD.VV (AsIf.RISCV.OnlineRescaleRVV), AND 2-pass global FlashAttention
 * (AsIf.OnlineSoftmax.online_pow2_eq_twopass)!
 */
#if defined(__APPLE__)
    .section __TEXT,__text,regular,pure_instructions
    .globl _as_if_online_rescale_neon_loop
    .p2align 2
_as_if_online_rescale_neon_loop:
#else
    .text
    .globl as_if_online_rescale_neon_loop
    .type as_if_online_rescale_neon_loop, @function
    .p2align 2
as_if_online_rescale_neon_loop:
#endif
    dup     v2.4s, v0.s[0]
    cbz     x2, .Lor_done
.Lor_loop:
    ldr     q0, [x0]
    ldr     q1, [x1], #16
    fmul    v0.4s, v0.4s, v2.4s
    fadd    v0.4s, v0.4s, v1.4s
    str     q0, [x0], #16
    subs    x2, x2, #1
    b.ne    .Lor_loop
.Lor_done:
    ret
#if !defined(__APPLE__)
    .size as_if_online_rescale_neon_loop, .-as_if_online_rescale_neon_loop
    .section .note.GNU-stack,"",@progbits
#endif
