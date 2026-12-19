.text

/* Formally verified AVX-512 16-lane FP32 and 8-lane FP64 exact hypot(x, y) < r
   fast-path + ambiguity-mask kernels.

   Every lane with out_ambig[i] == 0 is proved in AsIf/X86/HypotBlock.lean to
   match exact IEEE-754 RN(sqrt(x[i]^2 + y[i]^2)) < r for ALL bit patterns
   (including NaNs, +-Inf, signed zeros, subnormals, and Pythagorean ties).

   System V AMD64 ABI:
     rdi = const float/double *x
     rsi = const float/double *y
     rdx = uint16_t/uint8_t *out_res
     rcx = uint16_t/uint8_t *out_ambig
     xmm0 = r       (positive finite radius)
     xmm1 = -cut_h  (-RN(m^2))
     xmm2 = eps     (uniform error bound > 0)
   Returns: eax = ambig mask (0 iff all lanes are unconditionally exact). */

.globl as_if_hypotf_lt_block16
.type as_if_hypotf_lt_block16, @function
.p2align 4
as_if_hypotf_lt_block16:
    movl    $0x7fffffff, %eax
    vpbroadcastd %eax, %zmm5
    vbroadcastss %xmm0, %zmm0
    vbroadcastss %xmm1, %zmm1
    vbroadcastss %xmm2, %zmm2
    vxorps  %zmm6, %zmm6, %zmm6
    vmovups (%rdi), %zmm3
    vmovups (%rsi), %zmm4
    vpandd  %zmm5, %zmm3, %zmm7
    vpandd  %zmm5, %zmm4, %zmm8
    vcmpps  $17, %zmm0, %zmm7, %k1
    vcmpps  $17, %zmm0, %zmm8, %k1{%k1}
    vfmadd231ps %zmm3, %zmm3, %zmm1
    vfmadd231ps %zmm4, %zmm4, %zmm1
    vpandd  %zmm5, %zmm1, %zmm7
    vcmpps  $18, %zmm2, %zmm7, %k2{%k1}
    vcmpps  $17, %zmm6, %zmm1, %k3{%k1}
    kmovw   %k3, (%rdx)
    kmovw   %k2, (%rcx)
    kmovw   %k2, %eax
    vzeroupper
    ret
.size as_if_hypotf_lt_block16, .-as_if_hypotf_lt_block16
.globl as_if_hypotf_lt_block16_end
.hidden as_if_hypotf_lt_block16_end
as_if_hypotf_lt_block16_end:

.globl as_if_hypot_lt_block8
.type as_if_hypot_lt_block8, @function
.p2align 4
as_if_hypot_lt_block8:
    movabsq $0x7fffffffffffffff, %rax
    vpbroadcastq %rax, %zmm5
    vbroadcastsd %xmm0, %zmm0
    vbroadcastsd %xmm1, %zmm1
    vbroadcastsd %xmm2, %zmm2
    vxorpd  %zmm6, %zmm6, %zmm6
    vmovupd (%rdi), %zmm3
    vmovupd (%rsi), %zmm4
    vpandq  %zmm5, %zmm3, %zmm7
    vpandq  %zmm5, %zmm4, %zmm8
    vcmppd  $17, %zmm0, %zmm7, %k1
    vcmppd  $17, %zmm0, %zmm8, %k1{%k1}
    vfmadd231pd %zmm3, %zmm3, %zmm1
    vfmadd231pd %zmm4, %zmm4, %zmm1
    vpandq  %zmm5, %zmm1, %zmm7
    vcmppd  $18, %zmm2, %zmm7, %k2{%k1}
    vcmppd  $17, %zmm6, %zmm1, %k3{%k1}
    kmovb   %k3, (%rdx)
    kmovb   %k2, (%rcx)
    kmovw   %k2, %eax
    vzeroupper
    ret
.size as_if_hypot_lt_block8, .-as_if_hypot_lt_block8
.globl as_if_hypot_lt_block8_end
.hidden as_if_hypot_lt_block8_end
as_if_hypot_lt_block8_end:

/* High-throughput row loop for FP32 hypotf(x, y) < r (2x unrolled = 32 floats/iter).
   System V ABI:
     rdi = const float *x
     rsi = const float *y
     rdx = uint16_t *out_res     (n_blocks uint16_t bitmasks)
     rcx = uint64_t *amb_log     (compact log of (block_idx << 16) | amb_mask, cap >= n_blocks)
     r8  = uint64_t n_blocks     (number of 16-float blocks)
     xmm0 = r, xmm1 = -cut_h, xmm2 = eps
   Returns: rax = number of entries appended to amb_log (0 => ZERO ambiguous lanes!). */
.globl as_if_hypotf_lt_row
.type as_if_hypotf_lt_row, @function
.p2align 4
as_if_hypotf_lt_row:
    movl    $0x7fffffff, %eax
    vpbroadcastd %eax, %zmm5
    vbroadcastss %xmm0, %zmm0
    vbroadcastss %xmm1, %zmm1
    vbroadcastss %xmm2, %zmm2
    vxorps  %zmm6, %zmm6, %zmm6
    xorl    %eax, %eax                   # rax = amb_log count
    testq   %r8, %r8
    jz      .Lf32_done
    xorl    %r9d, %r9d
.p2align 4
.Lf32_loop2:
    leaq    2(%r9), %r10
    cmpq    %r8, %r10
    ja      .Lf32_tail1
    movq    %r9, %r11
    shlq    $6, %r11                     # byte offset = r9 * 64
    vmovups (%rdi,%r11), %zmm3
    vmovups (%rsi,%r11), %zmm4
    vmovups 64(%rdi,%r11), %zmm13
    vmovups 64(%rsi,%r11), %zmm14
    vpandd  %zmm5, %zmm3, %zmm7
    vpandd  %zmm5, %zmm4, %zmm8
    vpandd  %zmm5, %zmm13, %zmm17
    vpandd  %zmm5, %zmm14, %zmm18
    vmovaps %zmm1, %zmm9
    vmovaps %zmm1, %zmm19
    vcmpps  $17, %zmm0, %zmm7, %k1
    vcmpps  $17, %zmm0, %zmm17, %k4
    vcmpps  $17, %zmm0, %zmm8, %k1{%k1}
    vcmpps  $17, %zmm0, %zmm18, %k4{%k4}
    vfmadd231ps %zmm3, %zmm3, %zmm9
    vfmadd231ps %zmm13, %zmm13, %zmm19
    vfmadd231ps %zmm4, %zmm4, %zmm9
    vfmadd231ps %zmm14, %zmm14, %zmm19
    vpandd  %zmm5, %zmm9, %zmm7
    vpandd  %zmm5, %zmm19, %zmm17
    vcmpps  $18, %zmm2, %zmm7, %k2{%k1}
    vcmpps  $18, %zmm2, %zmm17, %k5{%k4}
    vcmpps  $17, %zmm6, %zmm9, %k3{%k1}
    vcmpps  $17, %zmm6, %zmm19, %k6{%k4}
    kmovw   %k3, (%rdx,%r9,2)
    kmovw   %k6, 2(%rdx,%r9,2)
    korw    %k2, %k5, %k0
    kortestw %k0, %k0
    jnz     .Lf32_slow2
.Lf32_next2:
    addq    $2, %r9
    jmp     .Lf32_loop2
.Lf32_slow2:
    kmovw   %k2, %r10d
    testl   %r10d, %r10d
    jz      .Lf32_slow2_b
    movq    %r9, %r11
    shlq    $16, %r11
    orq     %r10, %r11
    movq    %r11, (%rcx,%rax,8)
    incq    %rax
.Lf32_slow2_b:
    kmovw   %k5, %r10d
    testl   %r10d, %r10d
    jz      .Lf32_next2
    leaq    1(%r9), %r11
    shlq    $16, %r11
    orq     %r10, %r11
    movq    %r11, (%rcx,%rax,8)
    incq    %rax
    jmp     .Lf32_next2
.Lf32_tail1:
    cmpq    %r8, %r9
    jae     .Lf32_done
    movq    %r9, %r11
    shlq    $6, %r11
    vmovups (%rdi,%r11), %zmm3
    vmovups (%rsi,%r11), %zmm4
    vpandd  %zmm5, %zmm3, %zmm7
    vpandd  %zmm5, %zmm4, %zmm8
    vmovaps %zmm1, %zmm9
    vcmpps  $17, %zmm0, %zmm7, %k1
    vcmpps  $17, %zmm0, %zmm8, %k1{%k1}
    vfmadd231ps %zmm3, %zmm3, %zmm9
    vfmadd231ps %zmm4, %zmm4, %zmm9
    vpandd  %zmm5, %zmm9, %zmm7
    vcmpps  $18, %zmm2, %zmm7, %k2{%k1}
    vcmpps  $17, %zmm6, %zmm9, %k3{%k1}
    kmovw   %k3, (%rdx,%r9,2)
    kortestw %k2, %k2
    jz      .Lf32_done
    kmovw   %k2, %r10d
    movq    %r9, %r11
    shlq    $16, %r11
    orq     %r10, %r11
    movq    %r11, (%rcx,%rax,8)
    incq    %rax
.Lf32_done:
    vzeroupper
    ret
.size as_if_hypotf_lt_row, .-as_if_hypotf_lt_row
.globl as_if_hypotf_lt_row_end
.hidden as_if_hypotf_lt_row_end
as_if_hypotf_lt_row_end:

/* High-throughput row loop for FP64 hypot(x, y) < r (2x unrolled = 16 doubles/iter). */
.globl as_if_hypot_lt_row
.type as_if_hypot_lt_row, @function
.p2align 4
as_if_hypot_lt_row:
    movabsq $0x7fffffffffffffff, %rax
    vpbroadcastq %rax, %zmm5
    vbroadcastsd %xmm0, %zmm0
    vbroadcastsd %xmm1, %zmm1
    vbroadcastsd %xmm2, %zmm2
    vxorpd  %zmm6, %zmm6, %zmm6
    xorl    %eax, %eax                   # rax = amb_log count
    testq   %r8, %r8
    jz      .Lf64_done
    xorl    %r9d, %r9d
.p2align 4
.Lf64_loop2:
    leaq    2(%r9), %r10
    cmpq    %r8, %r10
    ja      .Lf64_tail1
    movq    %r9, %r11
    shlq    $6, %r11
    vmovupd (%rdi,%r11), %zmm3
    vmovupd (%rsi,%r11), %zmm4
    vmovupd 64(%rdi,%r11), %zmm13
    vmovupd 64(%rsi,%r11), %zmm14
    vpandq  %zmm5, %zmm3, %zmm7
    vpandq  %zmm5, %zmm4, %zmm8
    vpandq  %zmm5, %zmm13, %zmm17
    vpandq  %zmm5, %zmm14, %zmm18
    vmovapd %zmm1, %zmm9
    vmovapd %zmm1, %zmm19
    vcmppd  $17, %zmm0, %zmm7, %k1
    vcmppd  $17, %zmm0, %zmm17, %k4
    vcmppd  $17, %zmm0, %zmm8, %k1{%k1}
    vcmppd  $17, %zmm0, %zmm18, %k4{%k4}
    vfmadd231pd %zmm3, %zmm3, %zmm9
    vfmadd231pd %zmm13, %zmm13, %zmm19
    vfmadd231pd %zmm4, %zmm4, %zmm9
    vfmadd231pd %zmm14, %zmm14, %zmm19
    vpandq  %zmm5, %zmm9, %zmm7
    vpandq  %zmm5, %zmm19, %zmm17
    vcmppd  $18, %zmm2, %zmm7, %k2{%k1}
    vcmppd  $18, %zmm2, %zmm17, %k5{%k4}
    vcmppd  $17, %zmm6, %zmm9, %k3{%k1}
    vcmppd  $17, %zmm6, %zmm19, %k6{%k4}
    kmovb   %k3, (%rdx,%r9)
    kmovb   %k6, 1(%rdx,%r9)
    korb    %k2, %k5, %k0
    kortestb %k0, %k0
    jnz     .Lf64_slow2
.Lf64_next2:
    addq    $2, %r9
    jmp     .Lf64_loop2
.Lf64_slow2:
    kmovb   %k2, %r10d
    testl   %r10d, %r10d
    jz      .Lf64_slow2_b
    movq    %r9, %r11
    shlq    $16, %r11
    orq     %r10, %r11
    movq    %r11, (%rcx,%rax,8)
    incq    %rax
.Lf64_slow2_b:
    kmovb   %k5, %r10d
    testl   %r10d, %r10d
    jz      .Lf64_next2
    leaq    1(%r9), %r11
    shlq    $16, %r11
    orq     %r10, %r11
    movq    %r11, (%rcx,%rax,8)
    incq    %rax
    jmp     .Lf64_next2
.Lf64_tail1:
    cmpq    %r8, %r9
    jae     .Lf64_done
    movq    %r9, %r11
    shlq    $6, %r11
    vmovupd (%rdi,%r11), %zmm3
    vmovupd (%rsi,%r11), %zmm4
    vpandq  %zmm5, %zmm3, %zmm7
    vpandq  %zmm5, %zmm4, %zmm8
    vmovapd %zmm1, %zmm9
    vcmppd  $17, %zmm0, %zmm7, %k1
    vcmppd  $17, %zmm0, %zmm8, %k1{%k1}
    vfmadd231pd %zmm3, %zmm3, %zmm9
    vfmadd231pd %zmm4, %zmm4, %zmm9
    vpandq  %zmm5, %zmm9, %zmm7
    vcmppd  $18, %zmm2, %zmm7, %k2{%k1}
    vcmppd  $17, %zmm6, %zmm9, %k3{%k1}
    kmovb   %k3, (%rdx,%r9)
    kortestb %k2, %k2
    jz      .Lf64_done
    kmovb   %k2, %r10d
    movq    %r9, %r11
    shlq    $16, %r11
    orq     %r10, %r11
    movq    %r11, (%rcx,%rax,8)
    incq    %rax
.Lf64_done:
    vzeroupper
    ret
.size as_if_hypot_lt_row, .-as_if_hypot_lt_row
.globl as_if_hypot_lt_row_end
.hidden as_if_hypot_lt_row_end
as_if_hypot_lt_row_end:

/* Formally verified branchless widened binary64 Sterbenz 8-lane FP32
   hypotf(x, y) < r kernel (ZERO sqrt, ZERO division, ZERO fallback!).
   Exact for ALL 2^64 bit patterns (x[i], y[i]) and ANY finite positive
   binary32 threshold r (both even and odd bit parity).

   System V AMD64 ABI:
     rdi  = const float *x       (8 floats = 32 bytes)
     rsi  = const float *y       (8 floats = 32 bytes)
     edx  = uint32_t r_odd       (r_bits & 1: 0 for even r, nonzero for odd r)
     xmm0 = double r             (exact widened (double)r32)
     xmm1 = double m2            (exact squared midpoint ((prev(r32)+r32)/2)^2)
   Returns: eax = 8-bit exact result mask (bit i == 1 iff hypotf(x[i], y[i]) < r). */
.globl as_if_hypotf_lt_f64_block8
.type as_if_hypotf_lt_f64_block8, @function
.p2align 4
as_if_hypotf_lt_f64_block8:
    vcvtps2pd (%rdi), %zmm2
    vcvtps2pd (%rsi), %zmm3
    movabsq $0x7fffffffffffffff, %rax
    vpbroadcastq %rax, %zmm4
    vbroadcastsd %xmm0, %zmm0
    vbroadcastsd %xmm1, %zmm1
    vpandq  %zmm4, %zmm2, %zmm2
    vpandq  %zmm4, %zmm3, %zmm3
    vcmppd  $17, %zmm0, %zmm2, %k1
    vcmppd  $17, %zmm0, %zmm3, %k1{%k1}
    vmulpd  %zmm2, %zmm2, %zmm2
    vmulpd  %zmm3, %zmm3, %zmm3
    vmaxpd  %zmm3, %zmm2, %zmm4
    vminpd  %zmm3, %zmm2, %zmm5
    vsubpd  %zmm4, %zmm1, %zmm1
    testl   %edx, %edx
    jnz     .Lf64b8_odd
    vcmppd  $17, %zmm1, %zmm5, %k2{%k1}
    kmovw   %k2, %eax
    vzeroupper
    ret
.Lf64b8_odd:
    vcmppd  $18, %zmm1, %zmm5, %k2{%k1}
    kmovw   %k2, %eax
    vzeroupper
    ret
.size as_if_hypotf_lt_f64_block8, .-as_if_hypotf_lt_f64_block8
.globl as_if_hypotf_lt_f64_block8_end
.hidden as_if_hypotf_lt_f64_block8_end
as_if_hypotf_lt_f64_block8_end:

.section .note.GNU-stack,"",@progbits
