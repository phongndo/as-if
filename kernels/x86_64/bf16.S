/* SysV: uint32_t as_if_bf16(uint32_t bits). No floating-point operations. */
.text
.globl as_if_bf16
.type as_if_bf16, @function
as_if_bf16:
    movl    %edi, %eax
    shrl    $16, %eax
    orl     $0x40, %eax          /* quiet NaN candidate */
    movl    %edi, %edx
    btl     $16, %edi            /* retained parity into carry */
    adcl    $0x7fff, %edx
    shrl    $16, %edx
    andl    $0x7fffffff, %edi
    cmpl    $0x7f800000, %edi
    cmovbel %edx, %eax
    ret
.size as_if_bf16, .-as_if_bf16
.globl as_if_bf16_end
.hidden as_if_bf16_end
as_if_bf16_end:
.section .note.GNU-stack,"",@progbits
