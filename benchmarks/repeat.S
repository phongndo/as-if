/* The array element types differ between C kernels and ggml. Dispatch by
 * System V ABI rather than calling an incompatible C function pointer.
 * repeat_rows(function, source, destination, elements, repetitions).
 * All counts fit both size_t and positive int64_t in these trials. */
.text
.p2align 6
.globl repeat_rows
.hidden repeat_rows
.type repeat_rows,@function
repeat_rows:
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    movq %rdi, %r12
    movq %rsi, %r13
    movq %rdx, %r14
    movq %rcx, %r15
    movq %r8, %rbx
    testq %rbx, %rbx
    jz 2f
    .p2align 5
1:
    movq %r13, %rdi
    movq %r14, %rsi
    movq %r15, %rdx
    callq *%r12
    decq %rbx
    jnz 1b
2:
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbx
    ret
.size repeat_rows, .-repeat_rows
.section .note.GNU-stack,"",@progbits
