/* AAPCS64 / Darwin: uint32_t as_if_bf16(uint32_t bits). */
.text
.p2align 2
#ifdef __APPLE__
.globl _as_if_bf16
_as_if_bf16:
#else
.globl as_if_bf16
.type as_if_bf16, %function
as_if_bf16:
#endif
    lsr     w1, w0, #16
    orr     w1, w1, #0x40
    ubfx    w2, w0, #16, #1
    add     w2, w0, w2
    mov     w3, #0x7fff
    add     w2, w2, w3
    lsr     w2, w2, #16
    and     w0, w0, #0x7fffffff
    mov     w3, #0x7f800000
    cmp     w0, w3
    csel    w0, w1, w2, hi
    ret
#ifndef __APPLE__
.size as_if_bf16, .-as_if_bf16
.section .note.GNU-stack,"",%progbits
#endif
