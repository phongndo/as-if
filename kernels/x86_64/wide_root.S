/* System V AMD64. Eight binary32 arguments and results in YMM0.
 * Positive finite lanes, gradual underflow and nearest-even. Each lane
 * widens before sqrt, divides at binary64 precision and narrows once.
 * See AsIf.X86.WideRootLeaf.run for the scope of the byte proof. */
.text
.intel_syntax noprefix
.globl as_if_wide_root8
.type as_if_wide_root8, @function
as_if_wide_root8:
    movabs rax, 0x3ff0000000000000
    vpbroadcastq zmm1, rax
    vcvtps2pd zmm0, ymm0
    vsqrtpd zmm0, zmm0
    vdivpd zmm0, zmm1, zmm0
    vcvtpd2ps ymm0, zmm0
    ret
.size as_if_wide_root8, .-as_if_wide_root8
.globl as_if_wide_root8_end
as_if_wide_root8_end:
.section .note.GNU-stack,"",@progbits
