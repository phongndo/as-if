/* Capture the uninstrumented tile's caller-visible results and scratch
 * registers. Recover the snapshot pointer from the stack into R11. */
#ifdef FIXED_ISA
#define VECTORS 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
#define SLOT 2184
#else
#define VECTORS 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21
#define SLOT 1544
#endif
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
    movq %r11, SLOT(%rcx)  /* RSP at callee entry */
    movq %r8, %rbx
    leaq 1(%r8), %rbp
    leaq 2(%r8), %r12
    leaq 3(%r8), %r13
    leaq 4(%r8), %r14
    leaq 5(%r8), %r15
    .irp j,VECTORS
    vpbroadcastq %r8, %zmm\j
    .endr
#ifdef FIXED_ISA
    movq %r9, %r11
    movq %r8, %rcx
    movq %r8, %r9
    movq %r8, %r10
#endif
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
    .irp j,VECTORS
    vmovdqu64 %zmm\j, 136+64*\j(%r11)
    .endr
    movq %rsp, %rax
    subq SLOT(%r11), %rax
    movq %rax, SLOT(%r11)
    leaq 1b(%rip), %rax
    xorq -8(%rsp), %rax
    movq %rax, SLOT+8(%r11)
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
#ifdef FIXED_ISA
observe observe_fixed, *%r11
#else
observe observe_tile, as_if_bf16_4x2
observe observe_narrow, as_if_bf16_4x2_narrow
#endif
.section .note.GNU-stack,"",@progbits
