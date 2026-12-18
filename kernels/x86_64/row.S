/* SysV: void as_if_bf16_row(const uint32_t *src, uint16_t *dst, size_t n).
 * Disjoint arrays or dst at/below src (including in-place packing).
 * AVX-512 F/BW/BF16, BMI2. No changes to MXCSR. */
.text
.p2align 6
.globl as_if_bf16_row
.type as_if_bf16_row, @function
as_if_bf16_row:
    cmpq $64, %rdx
    jb .Lexact
    movl $0x7fff, %eax
    vpbroadcastw %eax, %zmm0
.Lprobe:
    /* Hardware flushes every suspect input to signed zero. Test the
     * packed results, before writing either half of this group. */
    vmovdqu32 64(%rdi), %zmm3
    vcvtne2ps2bf16 (%rdi), %zmm3, %zmm3
    vptestnmw %zmm0, %zmm3, %k1
    vmovdqu32 192(%rdi), %zmm4
    vcvtne2ps2bf16 128(%rdi), %zmm4, %zmm4
    vptestnmw %zmm0, %zmm4, %k2
    kortestd %k1, %k2
    jnz .Lexact
    vmovdqu16 %zmm3, (%rsi)
    vmovdqu16 %zmm4, 64(%rsi)
    addq $256, %rdi
    addq $128, %rsi
    subq $64, %rdx
    cmpq $64, %rdx
    jae .Lprobe
.Lexact:
    /* On the first zero (either sign), switch to branch-free correction
     * for the rest of the row. This also handles all short rows. */
    testq %rdx, %rdx
    jz .Ldone
    movl $0x7f800000, %eax
    vpbroadcastd %eax, %zmm0
    movl $0x800000, %eax
    vpbroadcastd %eax, %zmm1
    movl $128, %eax
    vpbroadcastw %eax, %zmm2
    cmpq $32, %rdx
    jb .Ltail
.macro repair
    vptestnmd %zmm0, %zmm3, %k1
    vptestnmd %zmm0, %zmm4, %k2
    vpaddd %zmm1, %zmm3, %zmm3 {%k1}
    vpaddd %zmm1, %zmm4, %zmm4 {%k2}
    kunpckwd %k1, %k2, %k1
    vcvtne2ps2bf16 %zmm3, %zmm4, %zmm3
    vpsubw %zmm2, %zmm3, %zmm3 {%k1}
.endm
.Lfull:
    vmovdqu32 (%rdi), %zmm3
    vmovdqu32 64(%rdi), %zmm4
    repair
    vmovdqu16 %zmm3, (%rsi)
    addq $128, %rdi
    addq $64, %rsi
    subq $32, %rdx
    cmpq $32, %rdx
    jae .Lfull
    testq %rdx, %rdx
    jz .Ldone
.Ltail:
    movl $-1, %eax
    bzhil %edx, %eax, %eax
    kmovd %eax, %k3
    kshiftrd $16, %k3, %k4
    vmovdqu32 (%rdi), %zmm3 {%k3} {z}
    vmovdqu32 64(%rdi), %zmm4 {%k4} {z}
    repair
    vmovdqu16 %zmm3, (%rsi) {%k3}
.Ldone:
    vzeroupper
    ret
.size as_if_bf16_row, .-as_if_bf16_row
.globl as_if_bf16_row_end
.hidden as_if_bf16_row_end
as_if_bf16_row_end:
.section .note.GNU-stack,"",@progbits
