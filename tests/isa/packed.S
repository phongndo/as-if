/* Test-only SysV shim. Seed registers, call the actual uninstrumented
 * function, capture its outputs without altering CF or ZF. The output
 * pointer is saved on the stack, so no caller-saved register must survive. */
.text
.macro observe name, target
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
    leaq -8(%rsp), %rax
    movq %rax, 584(%rcx)
    movq %r8, %rax
    movq %r8, %rbx
    leaq 1(%r8), %rbp
    leaq 2(%r8), %r12
    leaq 3(%r8), %r13
    leaq 4(%r8), %r14
    leaq 5(%r8), %r15
    vpbroadcastq %r8, %zmm0
    vpbroadcastq %rbp, %zmm1
    vpbroadcastq %r12, %zmm2
    vpbroadcastq %r13, %zmm3
    vpbroadcastq %r14, %zmm4
    vpbroadcastq %r15, %zmm5
    leaq 6(%r8), %rcx
    vpbroadcastq %rcx, %zmm6
    kmovq %rbp, %k1
    kmovq %r12, %k2
    kmovq %r13, %k3
    kmovq %r14, %k4
    sahf
    call \target
1:
    movq (%rsp), %rcx
    movq %rax,   0(%rcx)
    movq %rdi,   8(%rcx)
    movq %rsi,  16(%rcx)
    movq %rdx,  24(%rcx)
    movq %rbx,  32(%rcx)
    movq %rbp,  40(%rcx)
    movq %r12,  48(%rcx)
    movq %r13,  56(%rcx)
    movq %r14,  64(%rcx)
    movq %r15,  72(%rcx)
    setc        80(%rcx)
    setz        88(%rcx)
    stmxcsr     96(%rcx)
    kmovq %k1, 104(%rcx)
    kmovq %k2, 112(%rcx)
    kmovq %k3, 120(%rcx)
    kmovq %k4, 128(%rcx)
    vmovdqu64 %zmm0, 136(%rcx)
    vmovdqu64 %zmm1, 200(%rcx)
    vmovdqu64 %zmm2, 264(%rcx)
    vmovdqu64 %zmm3, 328(%rcx)
    vmovdqu64 %zmm4, 392(%rcx)
    vmovdqu64 %zmm5, 456(%rcx)
    vmovdqu64 %zmm6, 520(%rcx)
    movq %rsp, %rax
    subq 584(%rcx), %rax
    movq %rax, 584(%rcx)
    leaq 1b(%rip), %rax
    xorq -8(%rsp), %rax
    movq %rax, 592(%rcx)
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

observe observe_row, as_if_bf16_row
observe observe_masked, as_if_bf16_masked
.section .note.GNU-stack,"",@progbits
