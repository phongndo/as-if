/* Capture the uninstrumented tile's caller-visible results and scratch
 * registers. Recover the snapshot pointer from the stack into R11. */
.text
.macro observe name, tile
.globl \name
.type \name,@function
\name:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    pushq %rcx
    leaq -8(%rsp), %r11
    movq %r11, 1544(%rcx)  /* RSP at callee entry */
    movq %r8, %rbx
    leaq 1(%r8), %rbp
    leaq 2(%r8), %r12
    leaq 3(%r8), %r13
    leaq 4(%r8), %r14
    leaq 5(%r8), %r15
    .irp j,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21
    vpbroadcastq %r8, %zmm\j
    .endr
    call \tile
1:
    movq (%rsp), %r11
    movq %rax,   0(%r11)
    movq %rcx,   8(%r11)
    movq %rdx,  16(%r11)
    movq %rbx,  24(%r11)
    movq %rbp,  32(%r11)
    movq %rsi,  40(%r11)
    movq %rdi,  48(%r11)
    movq %r8,   56(%r11)
    movq %r9,   64(%r11)
    movq %r10,  72(%r11)
    movq %r12,  80(%r11)
    movq %r13,  88(%r11)
    movq %r14,  96(%r11)
    movq %r15, 104(%r11)
    setc       112(%r11)
    setz       120(%r11)
    stmxcsr    128(%r11)
    .irp j,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21
    vmovdqu64 %zmm\j, 136+64*\j(%r11)
    .endr
    movq %rsp, %rax
    subq 1544(%r11), %rax
    movq %rax, 1544(%r11)
    leaq 1b(%rip), %rax
    xorq -8(%rsp), %rax
    movq %rax, 1552(%r11)
    vzeroupper
    addq $8, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size \name, .-\name
.endm
observe observe_tile, as_if_bf16_4x2
observe observe_narrow, as_if_bf16_4x2_narrow
.section .note.GNU-stack,"",@progbits
