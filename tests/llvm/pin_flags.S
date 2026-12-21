/* SysV x86-64, AVX2 + F16C. Load and restore MXCSR around precisely
 * the eight instructions of Pins.lean. No scratch address escapes. */
.text
.macro capture name merge
.globl \name
.type \name,@function
\name:
    pushq %rbx
    movq %rsi, %r9
    xorl %ebx, %ebx
    vmovd %edi, %xmm0
    vpxor %xmm2, %xmm2, %xmm2
    movl $0x77800000, %eax
    vmovd %eax, %xmm3
    vbroadcastss %xmm3, %xmm3
    vstmxcsr -4(%rsp)
    movl %ecx, -8(%rsp)
    vldmxcsr -8(%rsp)
\name\()_begin:
    vpinsrw $0, (%r9,%rbx), \merge, %xmm11
    vpinsrw $0, 34(%r9,%rbx), \merge, %xmm12
    vpunpcklwd %xmm12, %xmm11, %xmm11
    vcvtph2ps %xmm11, %xmm11
    vmulps %xmm3, %xmm11, %xmm11
    vbroadcastss %xmm11, %ymm10
    vmovshdup %xmm11, %xmm11
    vbroadcastss %xmm11, %ymm11
\name\()_end:
    vstmxcsr -8(%rsp)
    vldmxcsr -4(%rsp)
    vmovups %ymm10, (%rdx)
    vmovups %ymm11, 32(%rdx)
    movl -8(%rsp), %eax
    vzeroupper
    popq %rbx
    ret
.size \name, .-\name
.endm
capture stock, %xmm0
capture edited, %xmm2
.section .note.GNU-stack,"",@progbits
