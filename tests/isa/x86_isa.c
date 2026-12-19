#include <stdint.h>
#include <stdio.h>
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

static void emit_hex(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", p[i]);
}

static void run_vec(const char *name, op_fn fn, const void *end,
                    const uint8_t a[64], const uint8_t b[64], const uint8_t c[64],
                    uint64_t mask, int out_bytes) {
    uint8_t out[64];
    memset(out, 0xaa, sizeof(out));
    fn(a, b, c, out, mask);
    size_t code_len = (size_t)((const uint8_t *)end - (const uint8_t *)fn);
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

    return 0;
}
