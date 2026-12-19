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

/* Embedded rounding {rn-sae, rd-sae, ru-sae, rz-sae} binary/unary/FMA macros */
.macro DEF_ER_BIN32 name, mnem, rm
.globl isa_\name
.globl isa_\name\()_end
.p2align 4
isa_\name:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    \mnem \rm, %zmm1, %zmm0, %zmm2
    vmovups %zmm2, (%rcx)
    vzeroupper
    ret
isa_\name\()_end:
.endm

.macro DEF_ER_BIN64 name, mnem, rm
.globl isa_\name
.globl isa_\name\()_end
.p2align 4
isa_\name:
    vmovupd (%rdi), %zmm0
    vmovupd (%rsi), %zmm1
    \mnem \rm, %zmm1, %zmm0, %zmm2
    vmovupd %zmm2, (%rcx)
    vzeroupper
    ret
isa_\name\()_end:
.endm

.macro DEF_ER_UN32 name, mnem, rm
.globl isa_\name
.globl isa_\name\()_end
.p2align 4
isa_\name:
    vmovups (%rdi), %zmm0
    \mnem \rm, %zmm0, %zmm1
    vmovups %zmm1, (%rcx)
    vzeroupper
    ret
isa_\name\()_end:
.endm

.macro DEF_ER_UN64 name, mnem, rm
.globl isa_\name
.globl isa_\name\()_end
.p2align 4
isa_\name:
    vmovupd (%rdi), %zmm0
    \mnem \rm, %zmm0, %zmm1
    vmovupd %zmm1, (%rcx)
    vzeroupper
    ret
isa_\name\()_end:
.endm

.macro DEF_ER_FMA32 name, rm
.globl isa_\name
.globl isa_\name\()_end
.p2align 4
isa_\name:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vmovups (%rdx), %zmm2
    vfmadd213ps \rm, %zmm2, %zmm1, %zmm0
    vmovups %zmm0, (%rcx)
    vzeroupper
    ret
isa_\name\()_end:
.endm

.macro DEF_ER_FMA64 name, rm
.globl isa_\name
.globl isa_\name\()_end
.p2align 4
isa_\name:
    vmovupd (%rdi), %zmm0
    vmovupd (%rsi), %zmm1
    vmovupd (%rdx), %zmm2
    vfmadd213pd \rm, %zmm2, %zmm1, %zmm0
    vmovupd %zmm0, (%rcx)
    vzeroupper
    ret
isa_\name\()_end:
.endm

/* FP32 EVEX {er} across all 4 rounding modes */
DEF_ER_BIN32 vaddps_rn, vaddps, {rn-sae}
DEF_ER_BIN32 vaddps_rd, vaddps, {rd-sae}
DEF_ER_BIN32 vaddps_ru, vaddps, {ru-sae}
DEF_ER_BIN32 vaddps_rz, vaddps, {rz-sae}
DEF_ER_BIN32 vsubps_rd, vsubps, {rd-sae}
DEF_ER_BIN32 vsubps_ru, vsubps, {ru-sae}
DEF_ER_BIN32 vmulps_rd, vmulps, {rd-sae}
DEF_ER_BIN32 vmulps_ru, vmulps, {ru-sae}
DEF_ER_BIN32 vmulps_rz, vmulps, {rz-sae}
DEF_ER_BIN32 vdivps_rd, vdivps, {rd-sae}
DEF_ER_BIN32 vdivps_ru, vdivps, {ru-sae}
DEF_ER_BIN32 vdivps_rz, vdivps, {rz-sae}
DEF_ER_UN32  vsqrtps_rd, vsqrtps, {rd-sae}
DEF_ER_UN32  vsqrtps_ru, vsqrtps, {ru-sae}
DEF_ER_UN32  vsqrtps_rz, vsqrtps, {rz-sae}
DEF_ER_FMA32 vfmadd213ps_rd, {rd-sae}
DEF_ER_FMA32 vfmadd213ps_ru, {ru-sae}
DEF_ER_FMA32 vfmadd213ps_rz, {rz-sae}

/* FP64 EVEX {er} across all 4 rounding modes */
DEF_ER_BIN64 vaddpd_rn, vaddpd, {rn-sae}
DEF_ER_BIN64 vaddpd_rd, vaddpd, {rd-sae}
DEF_ER_BIN64 vaddpd_ru, vaddpd, {ru-sae}
DEF_ER_BIN64 vaddpd_rz, vaddpd, {rz-sae}
DEF_ER_BIN64 vsubpd_rd, vsubpd, {rd-sae}
DEF_ER_BIN64 vsubpd_ru, vsubpd, {ru-sae}
DEF_ER_BIN64 vmulpd_rd, vmulpd, {rd-sae}
DEF_ER_BIN64 vmulpd_ru, vmulpd, {ru-sae}
DEF_ER_BIN64 vmulpd_rz, vmulpd, {rz-sae}
DEF_ER_BIN64 vdivpd_rd, vdivpd, {rd-sae}
DEF_ER_BIN64 vdivpd_ru, vdivpd, {ru-sae}
DEF_ER_BIN64 vdivpd_rz, vdivpd, {rz-sae}
DEF_ER_UN64  vsqrtpd_rd, vsqrtpd, {rd-sae}
DEF_ER_UN64  vsqrtpd_ru, vsqrtpd, {ru-sae}
DEF_ER_UN64  vsqrtpd_rz, vsqrtpd, {rz-sae}
DEF_ER_FMA64 vfmadd213pd_rd, {rd-sae}
DEF_ER_FMA64 vfmadd213pd_ru, {ru-sae}
DEF_ER_FMA64 vfmadd213pd_rz, {rz-sae}

/* VCVTPD2PS with EVEX {er} */
.macro DEF_CVTPD2PS_ER name, rm
.globl isa_\name
.globl isa_\name\()_end
.p2align 4
isa_\name:
    vmovupd (%rdi), %zmm0
    vcvtpd2ps \rm, %zmm0, %ymm1
    vmovups %ymm1, (%rcx)
    vzeroupper
    ret
isa_\name\()_end:
.endm

DEF_CVTPD2PS_ER vcvtpd2ps_rd, {rd-sae}
DEF_CVTPD2PS_ER vcvtpd2ps_ru, {ru-sae}
DEF_CVTPD2PS_ER vcvtpd2ps_rz, {rz-sae}

/* VRNDSCALEPS / VRNDSCALEPD (all 4 rounding modes) */
.macro DEF_RNDSCALE32 imm
.globl isa_vrndscaleps_\imm
.globl isa_vrndscaleps_\imm\()_end
.p2align 4
isa_vrndscaleps_\imm:
    vmovups (%rdi), %zmm0
    vrndscaleps $\imm, %zmm0, %zmm1
    vmovups %zmm1, (%rcx)
    vzeroupper
    ret
isa_vrndscaleps_\imm\()_end:
.endm

.macro DEF_RNDSCALE64 imm
.globl isa_vrndscalepd_\imm
.globl isa_vrndscalepd_\imm\()_end
.p2align 4
isa_vrndscalepd_\imm:
    vmovupd (%rdi), %zmm0
    vrndscalepd $\imm, %zmm0, %zmm1
    vmovupd %zmm1, (%rcx)
    vzeroupper
    ret
isa_vrndscalepd_\imm\()_end:
.endm

DEF_RNDSCALE32 0
DEF_RNDSCALE32 1
DEF_RNDSCALE32 2
DEF_RNDSCALE32 3
DEF_RNDSCALE64 0
DEF_RNDSCALE64 1
DEF_RNDSCALE64 2
DEF_RNDSCALE64 3

/* Float <-> Int32 conversions */
.globl isa_vcvtps2dq
.globl isa_vcvtps2dq_end
.p2align 4
isa_vcvtps2dq:
    vmovups (%rdi), %zmm0
    vcvtps2dq %zmm0, %zmm1
    vmovdqu32 %zmm1, (%rcx)
    vzeroupper
    ret
isa_vcvtps2dq_end:

.globl isa_vcvtps2dq_rd
.globl isa_vcvtps2dq_rd_end
.p2align 4
isa_vcvtps2dq_rd:
    vmovups (%rdi), %zmm0
    vcvtps2dq {rd-sae}, %zmm0, %zmm1
    vmovdqu32 %zmm1, (%rcx)
    vzeroupper
    ret
isa_vcvtps2dq_rd_end:

.globl isa_vcvttps2dq
.globl isa_vcvttps2dq_end
.p2align 4
isa_vcvttps2dq:
    vmovups (%rdi), %zmm0
    vcvttps2dq %zmm0, %zmm1
    vmovdqu32 %zmm1, (%rcx)
    vzeroupper
    ret
isa_vcvttps2dq_end:

.globl isa_vcvtdq2ps
.globl isa_vcvtdq2ps_end
.p2align 4
isa_vcvtdq2ps:
    vmovdqu32 (%rdi), %zmm0
    vcvtdq2ps %zmm0, %zmm1
    vmovups %zmm1, (%rcx)
    vzeroupper
    ret
isa_vcvtdq2ps_end:

.globl isa_vcvtdq2ps_rd
.globl isa_vcvtdq2ps_rd_end
.p2align 4
isa_vcvtdq2ps_rd:
    vmovdqu32 (%rdi), %zmm0
    vcvtdq2ps {rd-sae}, %zmm0, %zmm1
    vmovups %zmm1, (%rcx)
    vzeroupper
    ret
isa_vcvtdq2ps_rd_end:

.globl isa_vcvtpd2dq
.globl isa_vcvtpd2dq_end
.p2align 4
isa_vcvtpd2dq:
    vmovupd (%rdi), %zmm0
    vcvtpd2dq %zmm0, %ymm1
    vmovups %ymm1, (%rcx)
    vzeroupper
    ret
isa_vcvtpd2dq_end:

.globl isa_vcvttpd2dq
.globl isa_vcvttpd2dq_end
.p2align 4
isa_vcvttpd2dq:
    vmovupd (%rdi), %zmm0
    vcvttpd2dq %zmm0, %ymm1
    vmovups %ymm1, (%rcx)
    vzeroupper
    ret
isa_vcvttpd2dq_end:

.globl isa_vcvtdq2pd
.globl isa_vcvtdq2pd_end
.p2align 4
isa_vcvtdq2pd:
    vmovdqu32 (%rdi), %zmm0
    vcvtdq2pd %ymm0, %zmm1
    vmovupd %zmm1, (%rcx)
    vzeroupper
    ret
isa_vcvtdq2pd_end:

/* VGETEXPPS / VGETEXPPD / VSCALEFPS / VSCALEFPD */
.globl isa_vgetexpps
.globl isa_vgetexpps_end
.p2align 4
isa_vgetexpps:
    vmovups (%rdi), %zmm0
    vgetexpps %zmm0, %zmm1
    vmovups %zmm1, (%rcx)
    vzeroupper
    ret
isa_vgetexpps_end:

.globl isa_vgetexppd
.globl isa_vgetexppd_end
.p2align 4
isa_vgetexppd:
    vmovupd (%rdi), %zmm0
    vgetexppd %zmm0, %zmm1
    vmovupd %zmm1, (%rcx)
    vzeroupper
    ret
isa_vgetexppd_end:

.globl isa_vscalefps
.globl isa_vscalefps_end
.p2align 4
isa_vscalefps:
    vmovups (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vscalefps %zmm1, %zmm0, %zmm2
    vmovups %zmm2, (%rcx)
    vzeroupper
    ret
isa_vscalefps_end:

.globl isa_vscalefpd
.globl isa_vscalefpd_end
.p2align 4
isa_vscalefpd:
    vmovupd (%rdi), %zmm0
    vmovupd (%rsi), %zmm1
    vscalefpd %zmm1, %zmm0, %zmm2
    vmovupd %zmm2, (%rcx)
    vzeroupper
    ret
isa_vscalefpd_end:

/* VPERMPS / VPERMPD / VPMULLD */
.globl isa_vpermps
.globl isa_vpermps_end
.p2align 4
isa_vpermps:
    vmovdqu32 (%rdi), %zmm0
    vmovups (%rsi), %zmm1
    vpermps %zmm1, %zmm0, %zmm2
    vmovups %zmm2, (%rcx)
    vzeroupper
    ret
isa_vpermps_end:

.globl isa_vpermpd
.globl isa_vpermpd_end
.p2align 4
isa_vpermpd:
    vmovdqu64 (%rdi), %zmm0
    vmovupd (%rsi), %zmm1
    vpermpd %zmm1, %zmm0, %zmm2
    vmovupd %zmm2, (%rcx)
    vzeroupper
    ret
isa_vpermpd_end:

.globl isa_vpmulld
.globl isa_vpmulld_end
.p2align 4
isa_vpmulld:
    vmovdqu32 (%rdi), %zmm0
    vmovdqu32 (%rsi), %zmm1
    vpmulld %zmm1, %zmm0, %zmm2
    vmovdqu32 %zmm2, (%rcx)
    vzeroupper
    ret
isa_vpmulld_end:

.section .note.GNU-stack,"",@progbits
