/* Exploratory AVX-512 schedules. Unrolled bulk loop; jump to a shared
 * exact row converter for the remaining elements. System V x86-64. */
.text

.macro constants
    movl $0x7f800000, %eax
    vpbroadcastd %eax, %zmm0
    movl $0x00800000, %eax
    vpbroadcastd %eax, %zmm1
    movl $128, %eax
    vpbroadcastw %eax, %zmm2
.endm

.macro exact in,out
    vmovdqu32 \in(%rdi), %zmm3
    vmovdqu32 \in+64(%rdi), %zmm4
    vptestnmd %zmm0, %zmm3, %k1
    vptestnmd %zmm0, %zmm4, %k2
    vpaddd %zmm1, %zmm3, %zmm3 {%k1}
    vpaddd %zmm1, %zmm4, %zmm4 {%k2}
    kunpckwd %k1, %k2, %k1
    vcvtne2ps2bf16 %zmm3, %zmm4, %zmm3
    vpsubw %zmm2, %zmm3, %zmm3 {%k1}
    vmovdqu16 %zmm3, \out(%rsi)
.endm

.macro single in,out
    vmovdqu32 \in(%rdi), %zmm3
    vptestnmd %zmm0, %zmm3, %k1
    vpaddd %zmm1, %zmm3, %zmm3 {%k1}
    vcvtneps2bf16 %zmm3, %ymm3
    vpsubw %ymm2, %ymm3, %ymm3 {%k1}
    vmovdqu %ymm3, \out(%rsi)
.endm

.macro scheduled name,count,unit
    .p2align 6
    .globl \name
    .type \name, @function
\name:
    cmpq $\count, %rdx
    jb 2f
    constants
    .p2align 5
1:
    .set offset,0
    .rept \count/\unit
    .if \unit==32
        exact 4*offset,2*offset
    .else
        single 4*offset,2*offset
    .endif
    .set offset,offset+\unit
    .endr
    addq $4*\count, %rdi
    addq $2*\count, %rsi
    subq $\count, %rdx
    cmpq $\count, %rdx
    jae 1b
    testq %rdx, %rdx
    jnz 2f
    vzeroupper
    ret
2:
    jmp packed_lift@PLT
    .size \name, .-\name
.endm

scheduled pair32,32,32
scheduled pair64,64,32
scheduled pair128,128,32
scheduled pair256,256,32
scheduled single64,64,16
scheduled single128,128,16

/* Test converted results. A nonzero exponent could never round to zero,
 * and every flushed input produced signed zero. False positives include
 * actual zeros. Do not write any row until the whole group has passed. */
.macro probe in,r,mask
    vmovdqu32 \in+64(%rdi), %zmm\r
    vcvtne2ps2bf16 \in(%rdi), %zmm\r, %zmm\r
    vptestnmw %zmm0, %zmm\r, %k\mask
.endm

.macro adaptive name,count
    .p2align 6
    .globl \name
    .type \name, @function
\name:
    cmpq $\count, %rdx
    jb 4f
    movl $0x7fff, %eax
    vpbroadcastw %eax, %zmm0
    .p2align 5
1:
    probe 0,3,1
    .if \count==32
        kortestd %k1, %k1
    .else
        probe 128,4,2
        .if \count==64
            kortestd %k1, %k2
        .else
            probe 256,5,3
            probe 384,6,4
            kord %k1, %k2, %k1
            kord %k3, %k4, %k3
            kortestd %k1, %k3
        .endif
    .endif
    jnz 3f
    vmovdqu16 %zmm3, (%rsi)
    .if \count>=64
        vmovdqu16 %zmm4, 64(%rsi)
    .endif
    .if \count==128
        vmovdqu16 %zmm5, 128(%rsi)
        vmovdqu16 %zmm6, 192(%rsi)
    .endif
2:
    addq $4*\count, %rdi
    addq $2*\count, %rsi
    subq $\count, %rdx
    cmpq $\count, %rdx
    jae 1b
    testq %rdx, %rdx
    jnz 4f
    vzeroupper
    ret
3:
    /* Recompute a group only. Later groups still use the fast path. */
    constants
    .set offset,0
    .rept \count/32
        exact 4*offset,2*offset
        .set offset,offset+32
    .endr
    movl $0x7fff, %eax
    vpbroadcastw %eax, %zmm0
    jmp 2b
4:
    jmp packed_lift@PLT
    .size \name, .-\name
.endm

adaptive probe32,32
adaptive probe64,64
adaptive probe128,128
.section .note.GNU-stack,"",@progbits
