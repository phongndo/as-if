/* System V AMD64. Eight binary32 arguments and results in YMM0.
 * The binary64 reciprocal and square root use the same widened input.
 * Positive finite lanes, nearest-even, gradual underflow and masked
 * exceptions. See AsIf.X86.WideParallelLeaf.run for the byte proof. */
.text
.intel_syntax noprefix
.globl as_if_wide_parallel8
.type as_if_wide_parallel8, @function
as_if_wide_parallel8:
    movabs rax, 0x3ff0000000000000
    vpbroadcastq zmm1, rax
    vcvtps2pd zmm0, ymm0
    vdivpd zmm1, zmm1, zmm0
    vsqrtpd zmm0, zmm0
    vmulpd zmm0, zmm0, zmm1
    vcvtpd2ps ymm0, zmm0
    ret
.size as_if_wide_parallel8, .-as_if_wide_parallel8
.globl as_if_wide_parallel8_end
as_if_wide_parallel8_end:
.section .note.GNU-stack,"",@progbits
