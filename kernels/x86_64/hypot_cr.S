.text

/* AVX-512 8-lane binary32 hypotf(x, y) core block with a slow-path mask.
   Byte proof: AsIf/X86/HypotCRBlock.lean.

   Computes exact binary64 widening: dx = (double)x, dy = (double)y,
   s = RN_64(dy^2 + dx^2), r = RN_64(sqrt(s)), h = RN_32(r), and sets bit i
   of the returned slow mask iff r < 2^-126, r >= 0x47efffff00000000 (near
   FLT_MAX / +-Inf / NaN), or r lies within 2 binary64 ULPs of a binary32
   halfway midpoint (((u - 0x0ffffffe) & 0x1fffffff) <= 4).

   For every lane i with slow[i] == 0, out[i] is the correctly rounded
   (nearest-even) hypot(x[i], y[i]), with NaN results equal to the model's
   quiet NaN word. The theorem covers every pair of input words.

   System V AMD64 ABI:
     rdi = const float *x    (8 floats = 32 bytes)
     rsi = const float *y    (8 floats = 32 bytes)
     rdx = float *out        (8 floats = 32 bytes)
   Returns: eax = 8-bit slow mask (0 => all 8 lanes resolved). */

.globl as_if_hypotf_cr_block8
.type as_if_hypotf_cr_block8, @function
.p2align 4
as_if_hypotf_cr_block8:
    vcvtps2pd  (%rdi), %zmm0
    vcvtps2pd  (%rsi), %zmm1
    vmulpd     %zmm0, %zmm0, %zmm2
    vfmadd231pd %zmm1, %zmm1, %zmm2
    vsqrtpd    %zmm2, %zmm2
    vcvtpd2ps  %zmm2, %ymm3
    vmovups    %ymm3, (%rdx)
    movl       $0x0ffffffe, %eax
    vpbroadcastq %rax, %zmm4
    vpsubq     %zmm4, %zmm2, %zmm3
    movl       $0x1fffffff, %eax
    vpbroadcastq %rax, %zmm4
    vpandq     %zmm4, %zmm3, %zmm3
    movl       $4, %eax
    vpbroadcastq %rax, %zmm4
    vpcmpuq    $2, %zmm4, %zmm3, %k1
    movabsq    $0x3810000000000000, %rax
    vpbroadcastq %rax, %zmm4
    vpcmpuq    $1, %zmm4, %zmm2, %k2
    movabsq    $0x47efffff00000000, %rax
    vpbroadcastq %rax, %zmm4
    vpcmpuq    $5, %zmm4, %zmm2, %k3
    korb       %k1, %k2, %k1
    korb       %k1, %k3, %k1
    kmovw      %k1, %eax
    vzeroupper
    ret
.size as_if_hypotf_cr_block8, .-as_if_hypotf_cr_block8
.globl as_if_hypotf_cr_block8_end
.hidden as_if_hypotf_cr_block8_end
as_if_hypotf_cr_block8_end:

.section .note.GNU-stack,"",@progbits
