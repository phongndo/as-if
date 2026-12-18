/* Call the loaded ggml symbol through the GOT, with by=0, nrc=1 on
 * the stack. Preserve the caller's registers; snapshot before reuse.
 * The two stores by the callee are observed without changing its text. */
.text
.globl observe_row
.type observe_row,@function
observe_row:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    pushq %r8
    pushq $1
    pushq $0
    leaq -8(%rsp), %r11
    movq %r11, 1304(%r8)
    movq %rdx, %rbx
    leaq 1(%rdx), %rbp
    leaq 2(%rdx), %r12
    leaq 3(%rdx), %r13
    leaq 4(%rdx), %r14
    leaq 5(%rdx), %r15
    .irp j,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17
    vpbroadcastq %rdx, %zmm\j
    .endr
    movq %rdx, %r10
    movl $0, %r8d
    movl $0, %edx
    call *ggml_vec_dot_bf16@GOTPCREL(%rip)
.Lrow_return:
    movq 16(%rsp), %r11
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
    .irp j,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17
    vmovdqu64 %zmm\j, 136+64*\j(%r11)
    .endr
    movq -16(%rsp), %r10
    movq %r10, 1288(%r11)
    movq %rsp, %rax
    subq 1304(%r11), %rax
    movq %rax, 1304(%r11)
    leaq .Lrow_return(%rip), %rax
    xorq -8(%rsp), %rax
    movq %rax, 1312(%r11)
    vzeroupper
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size observe_row, .-observe_row
.section .note.GNU-stack,"",@progbits
