/* SysV x86-64: (target, src, dst, elements, repetitions, receipt).
 * Receipt offsets match _Batch in row_dispatch.py. Both arms pay exactly
 * this instrumentation. The called function retains RBX, RBP and R12-R15.
 * Seven pushes align the stack before CALL. The saved receipt pointer is
 * above the row's return slot, outside the called function's red zone. */
.text
.p2align 6
.globl as_if_repeat_checked
.hidden as_if_repeat_checked
.type as_if_repeat_checked,@function
as_if_repeat_checked:
    .cfi_startproc
    pushq %rbx
    .cfi_adjust_cfa_offset 8
    .cfi_offset %rbx, -16
    pushq %r12
    .cfi_adjust_cfa_offset 8
    .cfi_offset %r12, -24
    pushq %r13
    .cfi_adjust_cfa_offset 8
    .cfi_offset %r13, -32
    pushq %r14
    .cfi_adjust_cfa_offset 8
    .cfi_offset %r14, -40
    pushq %r15
    .cfi_adjust_cfa_offset 8
    .cfi_offset %r15, -48
    pushq %rbp
    .cfi_adjust_cfa_offset 8
    .cfi_offset %rbp, -56
    pushq %r9
    .cfi_adjust_cfa_offset 8

    movq %rdi, %r12
    movq %rsi, %r13
    movq %rdx, %r14
    movq %rcx, %r15
    movq %r8, %rbx
    xorl %ebp, %ebp
    movq %r12, 0(%r9)
    movq %r13, 8(%r9)
    movq %r14, 16(%r9)
    movq %r15, 24(%r9)
    movq %rbx, 32(%r9)
    leaq -8(%rsp), %rax
    movq %rax, 56(%r9)
    leaq .Lreturned(%rip), %rax
    movq %rax, 64(%r9)
    stmxcsr 72(%r9)
    jmp .Lcheck

.Lcall:
    callq *%r12
.Lreturned:
    incq %rbp
    decq %rbx
    /* The popped return address is still in this caller's red zone. */
    movq (%rsp), %rax
    movq -8(%rsp), %rdx
    cmpq 64(%rax), %rdx
    jne .Lbad
.Lcheck:
    /* Check every set of live call operands and final preserved values. */
    movq (%rsp), %rax
    movq %r13, %rdi
    movq %r14, %rsi
    movq %r15, %rdx
    cmpq 0(%rax), %r12
    jne .Lbad
    cmpq 8(%rax), %rdi
    jne .Lbad
    cmpq 16(%rax), %rsi
    jne .Lbad
    cmpq 24(%rax), %rdx
    jne .Lbad
    leaq (%rbx,%rbp), %rcx
    cmpq 32(%rax), %rcx
    jne .Lbad
    testq %rbx, %rbx
    jnz .Lcall
    movl $0, 80(%rax)
    jmp .Lend
.Lbad:
    movl $1, 80(%rax)
.Lend:
    movq %rbp, 40(%rax)
    movq %rbx, 48(%rax)
    stmxcsr 76(%rax)

    addq $8, %rsp
    .cfi_adjust_cfa_offset -8
    popq %rbp
    .cfi_adjust_cfa_offset -8
    .cfi_restore %rbp
    popq %r15
    .cfi_adjust_cfa_offset -8
    .cfi_restore %r15
    popq %r14
    .cfi_adjust_cfa_offset -8
    .cfi_restore %r14
    popq %r13
    .cfi_adjust_cfa_offset -8
    .cfi_restore %r13
    popq %r12
    .cfi_adjust_cfa_offset -8
    .cfi_restore %r12
    popq %rbx
    .cfi_adjust_cfa_offset -8
    .cfi_restore %rbx
    ret
    .cfi_endproc
.size as_if_repeat_checked, .-as_if_repeat_checked
.section .note.GNU-stack,"",@progbits
