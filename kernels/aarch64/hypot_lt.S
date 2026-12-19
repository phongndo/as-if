/* AArch64 NEON 4-lane guarded 2-FMA hypotf(x, y) < r core block.
 * AAPCS64 ABI:
 *   x0 = const float *x      (4 lanes, 16 bytes)
 *   x1 = const float *y      (4 lanes, 16 bytes)
 *   x2 = uint32_t *lt_out    (4 lane masks: 0xffffffff or 0x00000000)
 *   x3 = uint32_t *amb_out   (4 lane masks: 0xffffffff if ambiguous else 0)
 *   s0 = float r             (threshold > 0)
 *   s1 = float neg_cut       (-cut)
 *   s2 = float eps           (uniform guard > 0)
 */
    .text
    .p2align 4
#ifdef __APPLE__
    .globl _as_if_hypotf_lt_block4
_as_if_hypotf_lt_block4:
#else
    .globl as_if_hypotf_lt_block4
    .type as_if_hypotf_lt_block4, @function
as_if_hypotf_lt_block4:
#endif
    dup     v0.4s, v0.s[0]
    dup     v1.4s, v1.s[0]
    dup     v2.4s, v2.s[0]
    ldr     q3, [x0]
    ldr     q4, [x1]
    fabs    v5.4s, v3.4s
    fabs    v6.4s, v4.4s
    fcmgt   v5.4s, v0.4s, v5.4s
    fcmgt   v6.4s, v0.4s, v6.4s
    and     v5.16b, v5.16b, v6.16b
    fmla    v1.4s, v3.4s, v3.4s
    fmla    v1.4s, v4.4s, v4.4s
    fabs    v6.4s, v1.4s
    fcmge   v6.4s, v2.4s, v6.4s
    and     v6.16b, v6.16b, v5.16b
    fcmlt   v7.4s, v1.4s, #0.0
    and     v7.16b, v7.16b, v5.16b
    str     q7, [x2]
    str     q6, [x3]
    ret
#ifndef __APPLE__
    .size as_if_hypotf_lt_block4, .-as_if_hypotf_lt_block4
    .section .note.GNU-stack,"",@progbits
#endif
