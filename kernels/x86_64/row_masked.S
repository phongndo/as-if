/* SysV: void as_if_bf16_masked(const uint32_t *src, uint16_t *dst, size_t n).
 * Disjoint arrays or dst at/below src (including in-place packing).
 * AVX-512 F/BW/BF16, BMI2. No changes to MXCSR.
 *
 * After a speculative pair, only the packed answers and their masks
 * remain. Reread exactly the positions ambiguous from these answers.
 * A failed probe changes no subsequent group's path. */
.text
.p2align 6
.globl as_if_bf16_masked
.type as_if_bf16_masked, @function
as_if_bf16_masked:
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
    jnz .Lretry
.Lcommit:
    vmovdqu16 %zmm3, (%rsi)
    vmovdqu16 %zmm4, 64(%rsi)
    addq $256, %rdi
    addq $128, %rsi
    subq $64, %rdx
    cmpq $64, %rdx
    jae .Lprobe
.Lexact:
    /* Fewer than 64 words remain. Keep this suffix byte-identical to
     * row.S. BF16MaskedCode.lean checks the reuse after relocation. */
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
.Lretry:
    /* A signed zero means the original exponent field was zero. Lift
     * those words by one binade, then subtract 128 after conversion.
     * Inactive load lanes are zeroed and never merged. All four loads
     * precede either store, including when packing in place. */
    movl $0x800000, %eax
    vpbroadcastd %eax, %zmm1
    movl $128, %eax
    vpbroadcastw %eax, %zmm2
.macro reread base, answer, mask
    kshiftrd $16, \mask, %k3
    vmovdqu32 \base(%rdi), %zmm5 {\mask} {z}
    vmovdqu32 \base+64(%rdi), %zmm6 {%k3} {z}
    vpaddd %zmm1, %zmm5, %zmm5
    vpaddd %zmm1, %zmm6, %zmm6
    vcvtne2ps2bf16 %zmm5, %zmm6, %zmm5
    vpsubw %zmm2, %zmm5, \answer {\mask}
.endm
    reread 0, %zmm3, %k1
    reread 128, %zmm4, %k2
    jmp .Lcommit
.size as_if_bf16_masked, .-as_if_bf16_masked
.globl as_if_bf16_masked_end
.hidden as_if_bf16_masked_end
as_if_bf16_masked_end:
.section .note.GNU-stack,"",@progbits
