.text

/* Small self-contained AVX-512 micro-kernels for hardware-vs-Lean differential
   validation of AsIf.X86.ISA (both binary decoding and execution semantics).
   System V AMD64 ABI: rdi = in0 (64B), rsi = in1 (64B), rdx = in2 (64B),
   rcx = out (64B), r8 = mask/scalar. */

.macro DEF_OP name, insn
.globl \name
.globl \name\()_end
.p2align 4
\name:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vmovups (%rdx), %zmm2
    kmovw %r8d, %k1
    \insn
    vmovups %zmm0, (%rcx)
    vzeroupper
    ret
\name\()_end:
.endm

/* FP32 binary + sqrt + FMA (unmasked & masked) */
DEF_OP isa_vaddps,      "vaddps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vsubps,      "vsubps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vmulps,      "vmulps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vdivps,      "vdivps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vminps,      "vminps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vmaxps,      "vmaxps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vandps,      "vandps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vorps,       "vorps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vxorps,      "vxorps %zmm1, %zmm0, %zmm0"
DEF_OP isa_vsqrtps,     "vsqrtps %zmm0, %zmm0"
DEF_OP isa_vfmadd132ps, "vfmadd132ps %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfmadd213ps, "vfmadd213ps %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfmadd231ps, "vfmadd231ps %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfmsub213ps, "vfmsub213ps %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfnmadd231ps,"vfnmadd231ps %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfnmsub213ps,"vfnmsub213ps %zmm2, %zmm1, %zmm0"
DEF_OP isa_vaddps_km,   "vaddps %zmm2, %zmm1, %zmm0{%k1}"
DEF_OP isa_vaddps_kz,   "vaddps %zmm2, %zmm1, %zmm0{%k1}{z}"
DEF_OP isa_vfmadd_bcst, "vfmadd231ps (%rsi){1to16}, %zmm1, %zmm0"

/* FP64 binary + sqrt + FMA (unmasked & masked) */
DEF_OP isa_vaddpd,      "vaddpd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vsubpd,      "vsubpd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vmulpd,      "vmulpd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vdivpd,      "vdivpd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vminpd,      "vminpd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vmaxpd,      "vmaxpd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vsqrtpd,     "vsqrtpd %zmm0, %zmm0"
DEF_OP isa_vfmadd213pd, "vfmadd213pd %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfmadd231pd, "vfmadd231pd %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfmsub213pd, "vfmsub213pd %zmm2, %zmm1, %zmm0"
DEF_OP isa_vfnmadd231pd,"vfnmadd231pd %zmm2, %zmm1, %zmm0"
DEF_OP isa_vaddpd_km,   "vaddpd %zmm2, %zmm1, %zmm0{%k1}"
DEF_OP isa_vaddpd_kz,   "vaddpd %zmm2, %zmm1, %zmm0{%k1}{z}"
DEF_OP isa_vfmadd64_bc, "vfmadd231pd (%rsi){1to8}, %zmm1, %zmm0"

/* Integer SIMD 32 & 64 */
DEF_OP isa_vpaddd,      "vpaddd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vpsubd,      "vpsubd %zmm1, %zmm0, %zmm0"
DEF_OP isa_vpmaxud,     "vpmaxud %zmm1, %zmm0, %zmm0"
DEF_OP isa_vpminud,     "vpminud %zmm1, %zmm0, %zmm0"
DEF_OP isa_vpaddq,      "vpaddq %zmm1, %zmm0, %zmm0"
DEF_OP isa_vpsubq,      "vpsubq %zmm1, %zmm0, %zmm0"
DEF_OP isa_vpmaxuq,     "vpmaxuq %zmm1, %zmm0, %zmm0"
DEF_OP isa_vpminuq,     "vpminuq %zmm1, %zmm0, %zmm0"

/* Comparison + opmask operations: store 16-bit mask to (%rcx) */
.macro DEF_CMP32 imm
.globl isa_vcmpps_\imm
.globl isa_vcmpps_\imm\()_end
.p2align 4
isa_vcmpps_\imm:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    kmovw %r8d, %k1
    vcmpps $\imm, %zmm1, %zmm0, %k2{%k1}
    kmovw %k2, (%rcx)
    vzeroupper
    ret
isa_vcmpps_\imm\()_end:
.endm

.macro DEF_CMP64 imm
.globl isa_vcmppd_\imm
.globl isa_vcmppd_\imm\()_end
.p2align 4
isa_vcmppd_\imm:
    vmovupd (%rdi), %zmm0
    vmovupd (%rsi), %zmm1
    kmovw %r8d, %k1
    vcmppd $\imm, %zmm1, %zmm0, %k2{%k1}
    kmovw %k2, (%rcx)
    vzeroupper
    ret
isa_vcmppd_\imm\()_end:
.endm

/* Key IEEE-754 predicates covering ordered/unordered, quiet/signaling, LT/LE/EQ/GT/GE/NEQ/ORD/UNORD */
DEF_CMP32 0
DEF_CMP32 1
DEF_CMP32 2
DEF_CMP32 3
DEF_CMP32 4
DEF_CMP32 5
DEF_CMP32 6
DEF_CMP32 7
DEF_CMP32 8
DEF_CMP32 12
DEF_CMP32 13
DEF_CMP32 14
DEF_CMP32 17
DEF_CMP32 18
DEF_CMP32 29
DEF_CMP32 30

DEF_CMP64 0
DEF_CMP64 1
DEF_CMP64 2
DEF_CMP64 3
DEF_CMP64 4
DEF_CMP64 7
DEF_CMP64 13
DEF_CMP64 14
DEF_CMP64 17
DEF_CMP64 18
DEF_CMP64 29
DEF_CMP64 30

/* Unsigned integer vector comparisons + mask ALU */
.globl isa_vpcmpud_5
.globl isa_vpcmpud_5_end
.p2align 4
isa_vpcmpud_5:
    vmovdqu32 (%rdi), %zmm0
    vmovdqu32 (%rsi), %zmm1
    kmovw %r8d, %k1
    vpcmpud $5, %zmm1, %zmm0, %k2
    kandw %k1, %k2, %k3
    korw %k1, %k2, %k4
    kxorw %k3, %k4, %k5
    kmovw %k5, (%rcx)
    vzeroupper
    ret
isa_vpcmpud_5_end:

/* Widening VCVTPS2PD (32B load -> 64B store) and VMOVAPD reg-reg */
.globl isa_vcvtps2pd
.globl isa_vcvtps2pd_end
.p2align 4
isa_vcvtps2pd:
    vcvtps2pd (%rdi), %zmm0
    vmovapd %zmm0, %zmm1
    vmovupd %zmm1, (%rcx)
    vzeroupper
    ret
isa_vcvtps2pd_end:

/* Narrowing VCVTPD2PS (64B load -> 32B VEX VMOVUPS %ymm store) */
.globl isa_vcvtpd2ps
.globl isa_vcvtpd2ps_end
.p2align 4
isa_vcvtpd2ps:
    vmovupd (%rdi), %zmm0
    vcvtpd2ps %zmm0, %ymm1
    vmovups %ymm1, (%rcx)
    vzeroupper
    ret
isa_vcvtpd2ps_end:

.section .note.GNU-stack,"",@progbits
