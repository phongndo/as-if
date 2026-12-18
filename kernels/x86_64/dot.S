/* System V AMD64: __m256 as_if_bf16_4x2(const void *a, const void *b, size_t k).
 * Four consecutive rows of k BF16s from a, two from b, k a positive
 * multiple of 64. Return four spatially adjacent results for b[0],
 * then four for b[1]. The two 32-element halves of each 64-element
 * step feed separate chains. DAZ and FTZ off for the final reduction.
 * Build the alternative as a different symbol in its own object. */
#ifdef NARROW_MERGE
#define TILE as_if_bf16_4x2_narrow
#define END_TILE as_if_bf16_4x2_narrow_end
#else
#define TILE as_if_bf16_4x2
#define END_TILE as_if_bf16_4x2_end
#endif
.text
.p2align 6
.globl TILE
.type TILE, @function
TILE:
    leaq (%rdi,%rdx,2), %rcx
    leaq (%rcx,%rdx,2), %r8
    leaq (%r8,%rdx,2), %r9
    leaq (%rsi,%rdx,2), %r10
    xorl %eax, %eax
    .irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    vxorps %zmm\r, %zmm\r, %zmm\r
    .endr
.Ldot:
    .macro half d, i, j, k, l, m, n, o, p
    vmovups \d(%rsi,%rax), %zmm16
    vmovups \d(%r10,%rax), %zmm17
    vmovups \d(%rdi,%rax), %zmm18
    vmovups \d(%rcx,%rax), %zmm19
    vmovups \d(%r8,%rax), %zmm20
    vmovups \d(%r9,%rax), %zmm21
    vdpbf16ps %zmm16, %zmm18, %zmm\i
    vdpbf16ps %zmm16, %zmm19, %zmm\j
    vdpbf16ps %zmm16, %zmm20, %zmm\k
    vdpbf16ps %zmm16, %zmm21, %zmm\l
    vdpbf16ps %zmm17, %zmm18, %zmm\m
    vdpbf16ps %zmm17, %zmm19, %zmm\n
    vdpbf16ps %zmm17, %zmm20, %zmm\o
    vdpbf16ps %zmm17, %zmm21, %zmm\p
    .endm
    half 0, 0,1,2,3,4,5,6,7
    half 64, 8,9,10,11,12,13,14,15
    addq $128, %rax
    subq $64, %rdx
    jnz .Ldot

    /* Combine each vector's lower and upper halves in their original
     * order. Fill the unused lanes with a second tree at every level. */
    .macro level op, lo, hi, i, j
    \op $\lo, %zmm\j, %zmm\i, %zmm16
    \op $\hi, %zmm\j, %zmm\i, %zmm17
    vaddps {rn-sae}, %zmm17, %zmm16, %zmm\i
    .endm
    level vshuff32x4, 0x44, 0xee, 0,4
    level vshuff32x4, 0x44, 0xee, 1,5
    level vshuff32x4, 0x44, 0xee, 2,6
    level vshuff32x4, 0x44, 0xee, 3,7
    level vshuff32x4, 0x44, 0xee, 8,12
    level vshuff32x4, 0x44, 0xee, 9,13
    level vshuff32x4, 0x44, 0xee, 10,14
    level vshuff32x4, 0x44, 0xee, 11,15
    level vshuff32x4, 0x88, 0xdd, 0,8
    level vshuff32x4, 0x88, 0xdd, 1,9
    level vshuff32x4, 0x88, 0xdd, 2,10
    level vshuff32x4, 0x88, 0xdd, 3,11
    level vshufps, 0x44, 0xee, 0,1
    level vshufps, 0x44, 0xee, 2,3
    level vshufps, 0x88, 0xdd, 0,2

    vextractf32x8 $1, %zmm0, %ymm1
#ifdef NARROW_MERGE
    /* The initial +0 is necessary when both trees return -0. Keep
     * embedded rounding, then zero the unspecified upper eight lanes. */
    vxorps %zmm2, %zmm2, %zmm2
    vaddps {rn-sae}, %zmm2, %zmm0, %zmm0
    vaddps {rn-sae}, %zmm1, %zmm0, %zmm0
    vextractf32x8 $0, %zmm0, %ymm0
#else
    vcvtps2pd {sae}, %ymm0, %zmm0
    vcvtps2pd {sae}, %ymm1, %zmm1
    vxorps %zmm2, %zmm2, %zmm2
    vaddpd {rn-sae}, %zmm2, %zmm0, %zmm0
    vaddpd {rn-sae}, %zmm1, %zmm0, %zmm0
    vcvtpd2ps {rn-sae}, %zmm0, %ymm0
#endif
    ret
.size TILE, .-TILE
.globl END_TILE
.hidden END_TILE
END_TILE:
.section .note.GNU-stack,"",@progbits
