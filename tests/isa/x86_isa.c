#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*op_fn)(const void *a, const void *b, const void *c, void *out, uint64_t mask);

#define DECL(name) extern void name(const void *, const void *, const void *, void *, uint64_t); extern char name##_end[];

DECL(isa_vaddps) DECL(isa_vsubps) DECL(isa_vmulps) DECL(isa_vdivps)
DECL(isa_vminps) DECL(isa_vmaxps) DECL(isa_vandps) DECL(isa_vorps) DECL(isa_vxorps)
DECL(isa_vsqrtps)
DECL(isa_vfmadd132ps) DECL(isa_vfmadd213ps) DECL(isa_vfmadd231ps)
DECL(isa_vfmsub213ps) DECL(isa_vfnmadd231ps) DECL(isa_vfnmsub213ps)
DECL(isa_vaddps_km) DECL(isa_vaddps_kz) DECL(isa_vfmadd_bcst)

DECL(isa_vaddpd) DECL(isa_vsubpd) DECL(isa_vmulpd) DECL(isa_vdivpd)
DECL(isa_vminpd) DECL(isa_vmaxpd) DECL(isa_vsqrtpd)
DECL(isa_vfmadd213pd) DECL(isa_vfmadd231pd) DECL(isa_vfmsub213pd) DECL(isa_vfnmadd231pd)
DECL(isa_vaddpd_km) DECL(isa_vaddpd_kz) DECL(isa_vfmadd64_bc)

DECL(isa_vpaddd) DECL(isa_vpsubd) DECL(isa_vpmaxud) DECL(isa_vpminud)
DECL(isa_vpaddq) DECL(isa_vpsubq) DECL(isa_vpmaxuq) DECL(isa_vpminuq)

DECL(isa_vcmpps_0) DECL(isa_vcmpps_1) DECL(isa_vcmpps_2) DECL(isa_vcmpps_3)
DECL(isa_vcmpps_4) DECL(isa_vcmpps_5) DECL(isa_vcmpps_6) DECL(isa_vcmpps_7)
DECL(isa_vcmpps_8) DECL(isa_vcmpps_12) DECL(isa_vcmpps_13) DECL(isa_vcmpps_14)
DECL(isa_vcmpps_17) DECL(isa_vcmpps_18) DECL(isa_vcmpps_29) DECL(isa_vcmpps_30)

DECL(isa_vcmppd_0) DECL(isa_vcmppd_1) DECL(isa_vcmppd_2) DECL(isa_vcmppd_3)
DECL(isa_vcmppd_4) DECL(isa_vcmppd_7) DECL(isa_vcmppd_13) DECL(isa_vcmppd_14)
DECL(isa_vcmppd_17) DECL(isa_vcmppd_18) DECL(isa_vcmppd_29) DECL(isa_vcmppd_30)

DECL(isa_vpcmpud_5)
DECL(isa_vcvtps2pd) DECL(isa_vcvtpd2ps)

DECL(isa_vaddps_rn) DECL(isa_vaddps_rd) DECL(isa_vaddps_ru) DECL(isa_vaddps_rz)
DECL(isa_vsubps_rd) DECL(isa_vsubps_ru)
DECL(isa_vmulps_rd) DECL(isa_vmulps_ru) DECL(isa_vmulps_rz)
DECL(isa_vdivps_rd) DECL(isa_vdivps_ru) DECL(isa_vdivps_rz)
DECL(isa_vsqrtps_rd) DECL(isa_vsqrtps_ru) DECL(isa_vsqrtps_rz)
DECL(isa_vfmadd213ps_rd) DECL(isa_vfmadd213ps_ru) DECL(isa_vfmadd213ps_rz)

DECL(isa_vaddpd_rn) DECL(isa_vaddpd_rd) DECL(isa_vaddpd_ru) DECL(isa_vaddpd_rz)
DECL(isa_vsubpd_rd) DECL(isa_vsubpd_ru)
DECL(isa_vmulpd_rd) DECL(isa_vmulpd_ru) DECL(isa_vmulpd_rz)
DECL(isa_vdivpd_rd) DECL(isa_vdivpd_ru) DECL(isa_vdivpd_rz)
DECL(isa_vsqrtpd_rd) DECL(isa_vsqrtpd_ru) DECL(isa_vsqrtpd_rz)
DECL(isa_vfmadd213pd_rd) DECL(isa_vfmadd213pd_ru) DECL(isa_vfmadd213pd_rz)

DECL(isa_vcvtpd2ps_rd) DECL(isa_vcvtpd2ps_ru) DECL(isa_vcvtpd2ps_rz)
DECL(isa_vrndscaleps_0) DECL(isa_vrndscaleps_1) DECL(isa_vrndscaleps_2) DECL(isa_vrndscaleps_3)
DECL(isa_vrndscalepd_0) DECL(isa_vrndscalepd_1) DECL(isa_vrndscalepd_2) DECL(isa_vrndscalepd_3)
DECL(isa_vcvtps2dq) DECL(isa_vcvtps2dq_rd) DECL(isa_vcvttps2dq)
DECL(isa_vcvtdq2ps) DECL(isa_vcvtdq2ps_rd)
DECL(isa_vcvtpd2dq) DECL(isa_vcvttpd2dq) DECL(isa_vcvtdq2pd)
DECL(isa_vgetexpps) DECL(isa_vgetexppd)
DECL(isa_vscalefps) DECL(isa_vscalefpd)
DECL(isa_vpermps) DECL(isa_vpermpd) DECL(isa_vpmulld)

static void emit_hex(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", p[i]);
}

static void run_vec(const char *name, op_fn fn, const void *end,
                    const uint8_t a[64], const uint8_t b[64], const uint8_t c[64],
                    uint64_t mask, int out_bytes) {
    uint8_t out[64];
    memset(out, 0xaa, sizeof(out));
    fn(a, b, c, out, mask);
    // Linked text symbols on ELF x86-64. Their C pointers do not refer
    // to elements of the same array, so subtract their integer addresses.
    uintptr_t start = (uintptr_t)fn, stop = (uintptr_t)end;
    if (stop <= start || stop - start > 4096) exit(EXIT_FAILURE);
    size_t code_len = (size_t)(stop - start);
    printf("%s %d %04llx ", name, out_bytes, (unsigned long long)mask);
    emit_hex((const uint8_t *)fn, code_len);
    putchar(' ');
    emit_hex(a, 64);
    putchar(' ');
    emit_hex(b, 64);
    putchar(' ');
    emit_hex(c, 64);
    putchar(' ');
    emit_hex(out, (size_t)out_bytes);
    putchar('\n');
}

int main(void) {
    // Adversarial binary32 edge cases: +0, -0, min subnormal, max subnormal, min normal,
    // 1.0, -1.0, next(1.0), 3.0, max finite, -max finite, +Inf, -Inf, qNaN, sNaN, Pythagorean tie
    uint32_t f32_a[16] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x007fffffu,
        0x00800000u, 0x3f800000u, 0xbf800000u, 0x3f800001u,
        0x40400000u, 0x7f7fffffu, 0xff7fffffu, 0x7f800000u,
        0xff800000u, 0x7fc00005u, 0x7f800007u, 0x3f19999fu
    };
    uint32_t f32_b[16] = {
        0x80000000u, 0x00000000u, 0x3f800000u, 0x807fffffu,
        0x00800001u, 0x3f800001u, 0x3f800000u, 0xbf800001u,
        0x40000000u, 0x7f7fffffu, 0x7f7fffffu, 0xff800000u,
        0x7fc00009u, 0x3f800000u, 0x7fc0000bu, 0x3f4cccd4u
    };
    uint32_t f32_c[16] = {
        0x00000000u, 0x80000000u, 0xbf800000u, 0x00000001u,
        0x3f000000u, 0xbf800000u, 0x3f800000u, 0x33800000u,
        0xc0c00000u, 0xff7fffffu, 0x7f800000u, 0x00000000u,
        0x3f800000u, 0x7f80000du, 0x3f800000u, 0xbf800009u
    };

    uint64_t f64_a[8] = {
        0x0000000000000000ULL, 0x8000000000000000ULL,
        0x0000000000000001ULL, 0x3ff0000000000000ULL,
        0xbff0000000000001ULL, 0x7fefffffffffffffULL,
        0x7ff0000000000000ULL, 0x7ff0000000000007ULL
    };
    uint64_t f64_b[8] = {
        0x8000000000000000ULL, 0x0000000000000000ULL,
        0x3ff0000000000000ULL, 0x3ff0000000000001ULL,
        0x3ff0000000000001ULL, 0x7fefffffffffffffULL,
        0xfff0000000000000ULL, 0x7ff800000000000bULL
    };
    uint64_t f64_c[8] = {
        0x8000000000000000ULL, 0x0000000000000000ULL,
        0xbff0000000000000ULL, 0xbff0000000000000ULL,
        0x3cb0000000000000ULL, 0xffefffffffffffffULL,
        0x3ff0000000000000ULL, 0x3fe3333333333335ULL
    };

    struct { const char *name; op_fn fn; const void *end; } ops32[] = {
        {"vaddps", isa_vaddps, isa_vaddps_end},
        {"vsubps", isa_vsubps, isa_vsubps_end},
        {"vmulps", isa_vmulps, isa_vmulps_end},
        {"vdivps", isa_vdivps, isa_vdivps_end},
        {"vminps", isa_vminps, isa_vminps_end},
        {"vmaxps", isa_vmaxps, isa_vmaxps_end},
        {"vandps", isa_vandps, isa_vandps_end},
        {"vorps",  isa_vorps,  isa_vorps_end},
        {"vxorps", isa_vxorps, isa_vxorps_end},
        {"vsqrtps", isa_vsqrtps, isa_vsqrtps_end},
        {"vfmadd132ps", isa_vfmadd132ps, isa_vfmadd132ps_end},
        {"vfmadd213ps", isa_vfmadd213ps, isa_vfmadd213ps_end},
        {"vfmadd231ps", isa_vfmadd231ps, isa_vfmadd231ps_end},
        {"vfmsub213ps", isa_vfmsub213ps, isa_vfmsub213ps_end},
        {"vfnmadd231ps", isa_vfnmadd231ps, isa_vfnmadd231ps_end},
        {"vfnmsub213ps", isa_vfnmsub213ps, isa_vfnmsub213ps_end},
        {"vaddps_km", isa_vaddps_km, isa_vaddps_km_end},
        {"vaddps_kz", isa_vaddps_kz, isa_vaddps_kz_end},
        {"vfmadd_bcst", isa_vfmadd_bcst, isa_vfmadd_bcst_end},
        {"vpaddd", isa_vpaddd, isa_vpaddd_end},
        {"vpsubd", isa_vpsubd, isa_vpsubd_end},
        {"vpmaxud", isa_vpmaxud, isa_vpmaxud_end},
        {"vpminud", isa_vpminud, isa_vpminud_end},
    };
    uint64_t masks[2] = { 0xffffu, 0xa55au };
    for (size_t i = 0; i < sizeof(ops32) / sizeof(ops32[0]); i++) {
        for (int m = 0; m < 2; m++)
            run_vec(ops32[i].name, ops32[i].fn, ops32[i].end,
                    (const uint8_t *)f32_a, (const uint8_t *)f32_b, (const uint8_t *)f32_c,
                    masks[m], 64);
    }

    struct { const char *name; op_fn fn; const void *end; } ops64[] = {
        {"vaddpd", isa_vaddpd, isa_vaddpd_end},
        {"vsubpd", isa_vsubpd, isa_vsubpd_end},
        {"vmulpd", isa_vmulpd, isa_vmulpd_end},
        {"vdivpd", isa_vdivpd, isa_vdivpd_end},
        {"vminpd", isa_vminpd, isa_vminpd_end},
        {"vmaxpd", isa_vmaxpd, isa_vmaxpd_end},
        {"vsqrtpd", isa_vsqrtpd, isa_vsqrtpd_end},
        {"vfmadd213pd", isa_vfmadd213pd, isa_vfmadd213pd_end},
        {"vfmadd231pd", isa_vfmadd231pd, isa_vfmadd231pd_end},
        {"vfmsub213pd", isa_vfmsub213pd, isa_vfmsub213pd_end},
        {"vfnmadd231pd", isa_vfnmadd231pd, isa_vfnmadd231pd_end},
        {"vaddpd_km", isa_vaddpd_km, isa_vaddpd_km_end},
        {"vaddpd_kz", isa_vaddpd_kz, isa_vaddpd_kz_end},
        {"vfmadd64_bc", isa_vfmadd64_bc, isa_vfmadd64_bc_end},
        {"vpaddq", isa_vpaddq, isa_vpaddq_end},
        {"vpsubq", isa_vpsubq, isa_vpsubq_end},
        {"vpmaxuq", isa_vpmaxuq, isa_vpmaxuq_end},
        {"vpminuq", isa_vpminuq, isa_vpminuq_end},
    };
    for (size_t i = 0; i < sizeof(ops64) / sizeof(ops64[0]); i++) {
        for (int m = 0; m < 2; m++)
            run_vec(ops64[i].name, ops64[i].fn, ops64[i].end,
                    (const uint8_t *)f64_a, (const uint8_t *)f64_b, (const uint8_t *)f64_c,
                    masks[m] & 0xffu, 64);
    }

    struct { const char *name; op_fn fn; const void *end; } cmps32[] = {
        {"vcmpps_0", isa_vcmpps_0, isa_vcmpps_0_end},
        {"vcmpps_1", isa_vcmpps_1, isa_vcmpps_1_end},
        {"vcmpps_2", isa_vcmpps_2, isa_vcmpps_2_end},
        {"vcmpps_3", isa_vcmpps_3, isa_vcmpps_3_end},
        {"vcmpps_4", isa_vcmpps_4, isa_vcmpps_4_end},
        {"vcmpps_5", isa_vcmpps_5, isa_vcmpps_5_end},
        {"vcmpps_6", isa_vcmpps_6, isa_vcmpps_6_end},
        {"vcmpps_7", isa_vcmpps_7, isa_vcmpps_7_end},
        {"vcmpps_8", isa_vcmpps_8, isa_vcmpps_8_end},
        {"vcmpps_12", isa_vcmpps_12, isa_vcmpps_12_end},
        {"vcmpps_13", isa_vcmpps_13, isa_vcmpps_13_end},
        {"vcmpps_14", isa_vcmpps_14, isa_vcmpps_14_end},
        {"vcmpps_17", isa_vcmpps_17, isa_vcmpps_17_end},
        {"vcmpps_18", isa_vcmpps_18, isa_vcmpps_18_end},
        {"vcmpps_29", isa_vcmpps_29, isa_vcmpps_29_end},
        {"vcmpps_30", isa_vcmpps_30, isa_vcmpps_30_end},
        {"vpcmpud_5", isa_vpcmpud_5, isa_vpcmpud_5_end},
    };
    for (size_t i = 0; i < sizeof(cmps32) / sizeof(cmps32[0]); i++) {
        for (int m = 0; m < 2; m++)
            run_vec(cmps32[i].name, cmps32[i].fn, cmps32[i].end,
                    (const uint8_t *)f32_a, (const uint8_t *)f32_b, (const uint8_t *)f32_c,
                    masks[m], 2);
    }

    struct { const char *name; op_fn fn; const void *end; } cmps64[] = {
        {"vcmppd_0", isa_vcmppd_0, isa_vcmppd_0_end},
        {"vcmppd_1", isa_vcmppd_1, isa_vcmppd_1_end},
        {"vcmppd_2", isa_vcmppd_2, isa_vcmppd_2_end},
        {"vcmppd_3", isa_vcmppd_3, isa_vcmppd_3_end},
        {"vcmppd_4", isa_vcmppd_4, isa_vcmppd_4_end},
        {"vcmppd_7", isa_vcmppd_7, isa_vcmppd_7_end},
        {"vcmppd_13", isa_vcmppd_13, isa_vcmppd_13_end},
        {"vcmppd_14", isa_vcmppd_14, isa_vcmppd_14_end},
        {"vcmppd_17", isa_vcmppd_17, isa_vcmppd_17_end},
        {"vcmppd_18", isa_vcmppd_18, isa_vcmppd_18_end},
        {"vcmppd_29", isa_vcmppd_29, isa_vcmppd_29_end},
        {"vcmppd_30", isa_vcmppd_30, isa_vcmppd_30_end},
    };
    for (size_t i = 0; i < sizeof(cmps64) / sizeof(cmps64[0]); i++) {
        for (int m = 0; m < 2; m++)
            run_vec(cmps64[i].name, cmps64[i].fn, cmps64[i].end,
                    (const uint8_t *)f64_a, (const uint8_t *)f64_b, (const uint8_t *)f64_c,
                    masks[m] & 0xffu, 2);
    }

    /* VCVTPS2PD (covering normal, subnormal, ±0, ±Inf, sNaN, qNaN payloads) */
    uint32_t f32_hi[16] = {0};
    memcpy(f32_hi, f32_a + 8, 32);
    run_vec("vcvtps2pd_lo", isa_vcvtps2pd, isa_vcvtps2pd_end,
            (const uint8_t *)f32_a, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffu, 64);
    run_vec("vcvtps2pd_hi", isa_vcvtps2pd, isa_vcvtps2pd_end,
            (const uint8_t *)f32_hi, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffu, 64);

    /* VCVTPD2PS (covering overflow, underflow, subnormal, ties-to-even, ±0, ±Inf, sNaN/qNaN) */
    static const uint64_t f64_cvt[8] = {
        0x3ff0000010000000ULL, /* 1.0 + 0.5 ulp_f32 (even tie -> 1.0) */
        0x3ff0000030000000ULL, /* 1.0 + 1.5 ulp_f32 (odd tie -> 1.0 + 2 ulp) */
        0x380fffffffffffffULL, /* just below FLT_MIN */
        0x36a0000000000000ULL, /* smallest binary32 subnormal 2^-149 */
        0x47efffffefffffffULL, /* just below binary32 overflow threshold */
        0x47effffff0000000ULL, /* exact binary32 overflow halfway -> +Inf */
        0x7ff0000000000001ULL, /* signaling NaN with payload 1 */
        0xfff8000020000000ULL, /* negative quiet NaN with payload */
    };
    run_vec("vcvtpd2ps_std", isa_vcvtpd2ps, isa_vcvtpd2ps_end,
            (const uint8_t *)f64_a, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 32);
    run_vec("vcvtpd2ps_edge", isa_vcvtpd2ps, isa_vcvtpd2ps_end,
            (const uint8_t *)f64_cvt, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 32);

    /* EVEX embedded rounding {rn-sae, rd-sae, ru-sae, rz-sae} for FP32 */
    struct { const char *name; op_fn fn; const void *end; } er32[] = {
        {"vaddps_rn", isa_vaddps_rn, isa_vaddps_rn_end},
        {"vaddps_rd", isa_vaddps_rd, isa_vaddps_rd_end},
        {"vaddps_ru", isa_vaddps_ru, isa_vaddps_ru_end},
        {"vaddps_rz", isa_vaddps_rz, isa_vaddps_rz_end},
        {"vsubps_rd", isa_vsubps_rd, isa_vsubps_rd_end},
        {"vsubps_ru", isa_vsubps_ru, isa_vsubps_ru_end},
        {"vmulps_rd", isa_vmulps_rd, isa_vmulps_rd_end},
        {"vmulps_ru", isa_vmulps_ru, isa_vmulps_ru_end},
        {"vmulps_rz", isa_vmulps_rz, isa_vmulps_rz_end},
        {"vdivps_rd", isa_vdivps_rd, isa_vdivps_rd_end},
        {"vdivps_ru", isa_vdivps_ru, isa_vdivps_ru_end},
        {"vdivps_rz", isa_vdivps_rz, isa_vdivps_rz_end},
        {"vsqrtps_rd", isa_vsqrtps_rd, isa_vsqrtps_rd_end},
        {"vsqrtps_ru", isa_vsqrtps_ru, isa_vsqrtps_ru_end},
        {"vsqrtps_rz", isa_vsqrtps_rz, isa_vsqrtps_rz_end},
        {"vfmadd213ps_rd", isa_vfmadd213ps_rd, isa_vfmadd213ps_rd_end},
        {"vfmadd213ps_ru", isa_vfmadd213ps_ru, isa_vfmadd213ps_ru_end},
        {"vfmadd213ps_rz", isa_vfmadd213ps_rz, isa_vfmadd213ps_rz_end},
    };
    for (size_t i = 0; i < sizeof(er32) / sizeof(er32[0]); i++)
        run_vec(er32[i].name, er32[i].fn, er32[i].end,
                (const uint8_t *)f32_a, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);

    /* EVEX embedded rounding {rn-sae, rd-sae, ru-sae, rz-sae} for FP64 */
    struct { const char *name; op_fn fn; const void *end; } er64[] = {
        {"vaddpd_rn", isa_vaddpd_rn, isa_vaddpd_rn_end},
        {"vaddpd_rd", isa_vaddpd_rd, isa_vaddpd_rd_end},
        {"vaddpd_ru", isa_vaddpd_ru, isa_vaddpd_ru_end},
        {"vaddpd_rz", isa_vaddpd_rz, isa_vaddpd_rz_end},
        {"vsubpd_rd", isa_vsubpd_rd, isa_vsubpd_rd_end},
        {"vsubpd_ru", isa_vsubpd_ru, isa_vsubpd_ru_end},
        {"vmulpd_rd", isa_vmulpd_rd, isa_vmulpd_rd_end},
        {"vmulpd_ru", isa_vmulpd_ru, isa_vmulpd_ru_end},
        {"vmulpd_rz", isa_vmulpd_rz, isa_vmulpd_rz_end},
        {"vdivpd_rd", isa_vdivpd_rd, isa_vdivpd_rd_end},
        {"vdivpd_ru", isa_vdivpd_ru, isa_vdivpd_ru_end},
        {"vdivpd_rz", isa_vdivpd_rz, isa_vdivpd_rz_end},
        {"vsqrtpd_rd", isa_vsqrtpd_rd, isa_vsqrtpd_rd_end},
        {"vsqrtpd_ru", isa_vsqrtpd_ru, isa_vsqrtpd_ru_end},
        {"vsqrtpd_rz", isa_vsqrtpd_rz, isa_vsqrtpd_rz_end},
        {"vfmadd213pd_rd", isa_vfmadd213pd_rd, isa_vfmadd213pd_rd_end},
        {"vfmadd213pd_ru", isa_vfmadd213pd_ru, isa_vfmadd213pd_ru_end},
        {"vfmadd213pd_rz", isa_vfmadd213pd_rz, isa_vfmadd213pd_rz_end},
    };
    for (size_t i = 0; i < sizeof(er64) / sizeof(er64[0]); i++)
        run_vec(er64[i].name, er64[i].fn, er64[i].end,
                (const uint8_t *)f64_a, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 64);

    /* VCVTPD2PS with EVEX {er} */
    run_vec("vcvtpd2ps_rd", isa_vcvtpd2ps_rd, isa_vcvtpd2ps_rd_end,
            (const uint8_t *)f64_cvt, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 32);
    run_vec("vcvtpd2ps_ru", isa_vcvtpd2ps_ru, isa_vcvtpd2ps_ru_end,
            (const uint8_t *)f64_cvt, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 32);
    run_vec("vcvtpd2ps_rz", isa_vcvtpd2ps_rz, isa_vcvtpd2ps_rz_end,
            (const uint8_t *)f64_cvt, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 32);

    /* VRNDSCALEPS / VRNDSCALEPD with fractional, negative, tie, ±0, ±Inf, NaN inputs */
    static const uint32_t f32_rnd[16] = {
        0x00000000u, 0x80000000u, 0x3f000000u, 0xbf000000u, /* +0, -0, +0.5, -0.5 */
        0x3fc00000u, 0xbfc00000u, 0x40200000u, 0xc0200000u, /* +1.5, -1.5, +2.5, -2.5 */
        0x3e800000u, 0xbe800000u, 0x4b000001u, 0xcb000001u, /* +0.25, -0.25, 2^23+1, -(2^23+1) */
        0x00000001u, 0x80000001u, 0x7f800000u, 0x7f800005u  /* +minsub, -minsub, +Inf, sNaN */
    };
    static const uint64_t f64_rnd[8] = {
        0x0000000000000000ULL, 0x8000000000000000ULL,
        0x3fe0000000000000ULL, 0xbfe0000000000000ULL, /* +0.5, -0.5 */
        0x3ff8000000000000ULL, 0xbff8000000000000ULL, /* +1.5, -1.5 */
        0x41dfffffffc00000ULL, 0x7ff0000000000007ULL  /* 2^31-1, sNaN */
    };
    run_vec("vrndscaleps_0", isa_vrndscaleps_0, isa_vrndscaleps_0_end,
            (const uint8_t *)f32_rnd, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vrndscaleps_1", isa_vrndscaleps_1, isa_vrndscaleps_1_end,
            (const uint8_t *)f32_rnd, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vrndscaleps_2", isa_vrndscaleps_2, isa_vrndscaleps_2_end,
            (const uint8_t *)f32_rnd, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vrndscaleps_3", isa_vrndscaleps_3, isa_vrndscaleps_3_end,
            (const uint8_t *)f32_rnd, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vrndscalepd_0", isa_vrndscalepd_0, isa_vrndscalepd_0_end,
            (const uint8_t *)f64_rnd, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 64);
    run_vec("vrndscalepd_1", isa_vrndscalepd_1, isa_vrndscalepd_1_end,
            (const uint8_t *)f64_rnd, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 64);
    run_vec("vrndscalepd_2", isa_vrndscalepd_2, isa_vrndscalepd_2_end,
            (const uint8_t *)f64_rnd, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 64);
    run_vec("vrndscalepd_3", isa_vrndscalepd_3, isa_vrndscalepd_3_end,
            (const uint8_t *)f64_rnd, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 64);

    /* Float <-> Int32 conversions (including out-of-range, -2^31, +2^31, ±0.5, NaN, ±Inf) */
    static const uint32_t f32_i32[16] = {
        0x00000000u, 0x80000000u, 0x3f000000u, 0xbf000000u,
        0x3fc00000u, 0xbfc00000u, 0x4effffffu, 0x4f000000u, /* max-in-range f32, +2^31 (OOB) */
        0xcf000000u, 0xcf000001u, 0x7f800000u, 0xff800000u, /* -2^31 (in range), < -2^31 (OOB), ±Inf */
        0x7fc00001u, 0x7f800003u, 0x42280000u, 0xc2280000u  /* qNaN, sNaN, +42.0, -42.0 */
    };
    static const int32_t s32_in[16] = {
        0, 1, -1, 42, -42, 16777216, 16777217, -16777217,
        16777218, 16777219, 2147483647, -2147483647 - 1,
        2147483520, -2147483520, 123456789, -123456789
    };
    run_vec("vcvtps2dq", isa_vcvtps2dq, isa_vcvtps2dq_end,
            (const uint8_t *)f32_i32, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vcvtps2dq_rd", isa_vcvtps2dq_rd, isa_vcvtps2dq_rd_end,
            (const uint8_t *)f32_i32, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vcvttps2dq", isa_vcvttps2dq, isa_vcvttps2dq_end,
            (const uint8_t *)f32_i32, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vcvtdq2ps", isa_vcvtdq2ps, isa_vcvtdq2ps_end,
            (const uint8_t *)s32_in, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vcvtdq2ps_rd", isa_vcvtdq2ps_rd, isa_vcvtdq2ps_rd_end,
            (const uint8_t *)s32_in, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vcvtpd2dq", isa_vcvtpd2dq, isa_vcvtpd2dq_end,
            (const uint8_t *)f64_rnd, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 32);
    run_vec("vcvttpd2dq", isa_vcvttpd2dq, isa_vcvttpd2dq_end,
            (const uint8_t *)f64_rnd, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 32);
    run_vec("vcvtdq2pd", isa_vcvtdq2pd, isa_vcvtdq2pd_end,
            (const uint8_t *)s32_in, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 64);

    /* VGETEXP / VSCALEF */
    static const uint32_t f32_scale[16] = {
        0x00000000u, 0x80000000u, 0x41200000u, 0xc1200000u, /* 0, -0, +10, -10 */
        0x43000000u, 0xc3000000u, 0x43800000u, 0xc3800000u, /* +128, -128, +256, -256 */
        0x3fc00000u, 0xbfc00000u, 0x7f800000u, 0xff800000u, /* +1.5, -1.5, +Inf, -Inf */
        0x7fc00003u, 0x7f800005u, 0x40800000u, 0xc0800000u  /* qNaN, sNaN, +4, -4 */
    };
    static const uint64_t f64_scale[8] = {
        0x0000000000000000ULL, 0x8000000000000000ULL,
        0x4024000000000000ULL, 0xc024000000000000ULL, /* +10, -10 */
        0x4090000000000000ULL, 0xc090000000000000ULL, /* +1024, -1024 */
        0x7ff0000000000000ULL, 0xfff0000000000000ULL  /* +Inf, -Inf */
    };
    run_vec("vgetexpps", isa_vgetexpps, isa_vgetexpps_end,
            (const uint8_t *)f32_a, (const uint8_t *)f32_b, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vgetexppd", isa_vgetexppd, isa_vgetexppd_end,
            (const uint8_t *)f64_a, (const uint8_t *)f64_b, (const uint8_t *)f64_c, 0xffu, 64);
    run_vec("vscalefps", isa_vscalefps, isa_vscalefps_end,
            (const uint8_t *)f32_a, (const uint8_t *)f32_scale, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vscalefpd", isa_vscalefpd, isa_vscalefpd_end,
            (const uint8_t *)f64_a, (const uint8_t *)f64_scale, (const uint8_t *)f64_c, 0xffu, 64);

    /* VPERMPS / VPERMPD / VPMULLD */
    static const uint32_t perm32[16] = { 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0 };
    static const uint64_t perm64[8]  = { 7, 6, 5, 4, 3, 2, 1, 0 };
    run_vec("vpermps", isa_vpermps, isa_vpermps_end,
            (const uint8_t *)perm32, (const uint8_t *)f32_a, (const uint8_t *)f32_c, 0xffffu, 64);
    run_vec("vpermpd", isa_vpermpd, isa_vpermpd_end,
            (const uint8_t *)perm64, (const uint8_t *)f64_a, (const uint8_t *)f64_c, 0xffu, 64);
    run_vec("vpmulld", isa_vpmulld, isa_vpmulld_end,
            (const uint8_t *)s32_in, (const uint8_t *)f32_a, (const uint8_t *)f32_c, 0xffffu, 64);

    return fflush(stdout) != 0 || ferror(stdout);
}
