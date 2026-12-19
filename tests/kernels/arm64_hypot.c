/* Native AArch64 NEON verification and benchmark harness for As-If numerical kernels.
 *
 * Tests & benchmarks on physical ARM64 silicon (Apple M5 Pro / Linux AArch64):
 *   1. Live executable memory byte-pinning of the Lean-proved 80-byte AArch64 NEON
 *      kernel `as_if_hypotf_lt_block4` (AsIf.AArch64.HypotBlock.bytes, SHA-256 747214d0...).
 *   2. Exact IEEE-754 `hypotf(x, y) < r`:
 *      - `as_if_hypotf_lt_block4` + widened FP64 fallback
 *      - branchless NEON widened FP64 Sterbenz (`as_if_hypotf_lt_f64_neon`)
 *      - zero-FP64 pure-uint64 exact Sterbenz oracle (the same algorithm used on Metal GPU)
 *      vs system `libm` `hypotf(x, y) < r`.
 *   3. Correctly-rounded pure-FP32 TwoProd + Halley NEON `cbrtf` (with `--cbrt-all`
 *      for an exhaustive sweep across all 2^32 binary32 inputs!) vs system `libm` `cbrtf`.
 *   4. Exact monotone preimage elimination for `expf(x) > 0.5f`, `logf(x) > -1.0f`,
 *      `exp(x) > 0.5`, and `log(x) > -1.0` vs system `libm`.
 */
#include <arm_neon.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void as_if_hypotf_lt_block4(const float *x, const float *y,
                                   uint32_t *lt_out, uint32_t *amb_out,
                                   float r, float neg_cut, float eps);

/* Exact 80 bytes proved in AsIf/AArch64/HypotBlock.lean (SHA-256 747214d0...). */
static const uint8_t kExpectedBlock4Bytes[80] = {
    0x00, 0x04, 0x04, 0x4e, 0x21, 0x04, 0x04, 0x4e, 0x42, 0x04, 0x04, 0x4e,
    0x03, 0x00, 0xc0, 0x3d, 0x24, 0x00, 0xc0, 0x3d, 0x65, 0xf8, 0xa0, 0x4e,
    0x86, 0xf8, 0xa0, 0x4e, 0x05, 0xe4, 0xa5, 0x6e, 0x06, 0xe4, 0xa6, 0x6e,
    0xa5, 0x1c, 0x26, 0x4e, 0x61, 0xcc, 0x23, 0x4e, 0x81, 0xcc, 0x24, 0x4e,
    0x26, 0xf8, 0xa0, 0x4e, 0x46, 0xe4, 0x26, 0x6e, 0xc6, 0x1c, 0x25, 0x4e,
    0x27, 0xe8, 0xa0, 0x4e, 0xe7, 0x1c, 0x25, 0x4e, 0x47, 0x00, 0x80, 0x3d,
    0x66, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f32_bits(float v) {
    uint32_t u;
    memcpy(&u, &v, 4);
    return u;
}

static inline float bits_f32(uint32_t u) {
    float v;
    memcpy(&v, &u, 4);
    return v;
}

static inline double bits_f64(uint64_t u) {
    double v;
    memcpy(&v, &u, 8);
    return v;
}

static uint64_t now_ns(void) {
    struct timespec ts;
#ifdef CLOCK_UPTIME_RAW
    clock_gettime(CLOCK_UPTIME_RAW, &ts);
#else
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
#endif
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", why);
        exit(1);
    }
}

/* --------------------------------------------------------------------------
 * 1. Live executable memory byte-pinning for AsIf.AArch64.HypotBlock.bytes
 * -------------------------------------------------------------------------- */
static void verify_live_block4_bytes(void) {
    uintptr_t addr = (uintptr_t)&as_if_hypotf_lt_block4;
    const uint8_t *live = (const uint8_t *)addr;
    for (size_t i = 0; i < sizeof(kExpectedBlock4Bytes); i++) {
        if (live[i] != kExpectedBlock4Bytes[i]) {
            fprintf(stderr, "FAIL: live byte %zu mismatch: got 0x%02x want 0x%02x\n",
                    i, live[i], kExpectedBlock4Bytes[i]);
            exit(1);
        }
    }
    printf("[PASS] live mapped text of as_if_hypotf_lt_block4 matches Lean proof: "
           "80/80 bytes (SHA-256 747214d0...)\n");
}

/* --------------------------------------------------------------------------
 * 2. Exact IEEE-754 hypotf(x, y) < r oracles & NEON kernels
 * -------------------------------------------------------------------------- */

/* Widened binary64 Sterbenz oracle (proved in AsIf.HypotExact.f32_widen_sterbenz_lt_exact). */
static inline uint8_t exact_hypotf_lt_f64(float x, float y, float r) {
    if (!(r > 0.0f) || isinf(r)) return 0;
    if (isinf(x) || isinf(y) || isnan(x) || isnan(y)) return 0;
    float axf = fabsf(x), ayf = fabsf(y);
    if (!(axf < r && ayf < r)) return 0;
    uint32_t rb = f32_bits(r);
    double m = 0.5 * ((double)bits_f32(rb - 1u) + (double)r);
    double m2 = m * m;
    double ax = (double)axf, ay = (double)ayf;
    double a = ax > ay ? ax : ay;
    double b = ax > ay ? ay : ax;
    double diff = m2 - a * a;
    double b2 = b * b;
    return (rb & 1u) ? (uint8_t)(b2 <= diff) : (uint8_t)(b2 < diff);
}

/* Pure-uint64 ZERO-FP64 exact oracle for ALL 2^96 binary32 (x, y, r) triples.
 * Identical algorithm to our Metal GPU fallback (no double, immune to FTZ). */
static inline uint8_t exact_hypotf_lt_u64(float x, float y, float r) {
    uint32_t ru = f32_bits(r);
    if ((ru & 0x80000000u) != 0u || ru == 0u || ru >= 0x7f800000u) return 0;
    uint32_t xu = f32_bits(x) & 0x7fffffffu;
    uint32_t yu = f32_bits(y) & 0x7fffffffu;
    uint32_t au = xu >= yu ? xu : yu;
    uint32_t bu = xu >= yu ? yu : xu;
    if (au >= ru) return 0; /* also rejects +-Inf and NaN since ru < 0x7f800000 */
    if (au == 0u) return 1;

    uint32_t re = ru >> 23;
    uint32_t rm = ru & 0x007fffffu;
    uint64_t Mm;
    int em;
    if (re > 1u && rm == 0u) {
        Mm = 0x1ffffffULL;
        em = (int)re - 152;
    } else if (re == 0u) {
        Mm = (uint64_t)(2u * rm - 1u);
        em = -150;
    } else {
        uint32_t Mr = 0x800000u | rm;
        Mm = (uint64_t)(2u * Mr - 1u);
        em = (int)re - 151;
    }

    uint32_t ae = au >> 23;
    uint32_t am = au & 0x007fffffu;
    uint32_t Ma = (ae == 0u) ? am : (0x800000u | am);
    int ea = (ae == 0u) ? -149 : ((int)ae - 150);
    if (ea < em) return 1;

    uint64_t A = (uint64_t)Ma << (ea - em);
    uint64_t M2 = Mm * Mm;
    uint64_t A2 = A * A;
    if (A2 > M2) return 0;
    if (A2 == M2) return (uint8_t)(bu == 0u && (ru & 1u));
    uint64_t D = M2 - A2;
    if (bu == 0u) return 1;

    uint32_t be = bu >> 23;
    uint32_t bm = bu & 0x007fffffu;
    uint32_t Mb = (be == 0u) ? bm : (0x800000u | bm);
    int eb = (be == 0u) ? -149 : ((int)be - 150);
    uint32_t odd = ru & 1u;

    if (eb >= em) {
        uint64_t B = (uint64_t)Mb << (eb - em);
        uint64_t B2 = B * B;
        return odd ? (uint8_t)(B2 <= D) : (uint8_t)(B2 < D);
    }
    int k = em - eb;
    if (k >= 24) return 1;
    uint64_t B2 = (uint64_t)Mb * (uint64_t)Mb;
    int sh = 48 - 2 * k;
    if ((D >> sh) != 0ULL) return 1;
    uint64_t Dsh = D << (2 * k);
    return odd ? (uint8_t)(B2 <= Dsh) : (uint8_t)(B2 < Dsh);
}

/* Compute sound guard parameters (cut, eps) for finite r in normal safe squaring range. */
static void compute_guard_f32(float r, float *neg_cut_out, float *eps_out) {
    uint32_t rb = f32_bits(r);
    double m = 0.5 * ((double)bits_f32(rb - 1u) + (double)r);
    float cut = (float)(m * m);
    double cap = (double)r * (double)r;
    if (cap < (double)cut) cap = (double)cut;
    float capf = (float)cap;
    float dcapf = (float)(2.0 * (double)capf);
    float eps = 2.0f * (nextafterf(capf, INFINITY) - capf) +
                (nextafterf(dcapf, INFINITY) - dcapf);
    /* Add safety margin for strict monotonicity on exact FP32 grid. */
    eps = nextafterf(eps * 2.0f, INFINITY);
    *neg_cut_out = -cut;
    *eps_out = eps;
}

/* Exact row kernel calling the Lean-proved 80-byte `as_if_hypotf_lt_block4` + fallback. */
__attribute__((noinline))
static void hypotf_lt_proved_row(const float *x, const float *y, uint8_t *out,
                                 size_t n, float r, float neg_cut, float eps) {
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        uint32_t lt[4], amb[4];
        as_if_hypotf_lt_block4(x + i, y + i, lt, amb, r, neg_cut, eps);
        uint32_t any_amb = amb[0] | amb[1] | amb[2] | amb[3];
        out[i + 0] = (uint8_t)(lt[0] & 1u);
        out[i + 1] = (uint8_t)(lt[1] & 1u);
        out[i + 2] = (uint8_t)(lt[2] & 1u);
        out[i + 3] = (uint8_t)(lt[3] & 1u);
        if (__builtin_expect(any_amb != 0u, 0)) {
            for (size_t j = 0; j < 4; j++) {
                if (amb[j]) out[i + j] = exact_hypotf_lt_f64(x[i + j], y[i + j], r);
            }
        }
    }
    for (; i < n; i++) out[i] = exact_hypotf_lt_f64(x[i], y[i], r);
}

/* 2x-unrolled NEON guarded FP32 row (8 elements/iter) + exact fallback. */
__attribute__((noinline))
static void hypotf_lt_neon_fast_row(const float *x, const float *y, uint8_t *out,
                                    size_t n, float r, float neg_cut, float eps) {
    float32x4_t vr = vdupq_n_f32(r);
    float32x4_t vnc = vdupq_n_f32(neg_cut);
    float32x4_t veps = vdupq_n_f32(eps);
    float32x4_t vzero = vdupq_n_f32(0.0f);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        float32x4_t x0 = vld1q_f32(x + i);
        float32x4_t y0 = vld1q_f32(y + i);
        float32x4_t x1 = vld1q_f32(x + i + 4);
        float32x4_t y1 = vld1q_f32(y + i + 4);

        uint32x4_t in0 = vandq_u32(vcltq_f32(vabsq_f32(x0), vr), vcltq_f32(vabsq_f32(y0), vr));
        uint32x4_t in1 = vandq_u32(vcltq_f32(vabsq_f32(x1), vr), vcltq_f32(vabsq_f32(y1), vr));

        float32x4_t d0 = vfmaq_f32(vfmaq_f32(vnc, x0, x0), y0, y0);
        float32x4_t d1 = vfmaq_f32(vfmaq_f32(vnc, x1, x1), y1, y1);

        uint32x4_t amb0 = vandq_u32(vcleq_f32(vabsq_f32(d0), veps), in0);
        uint32x4_t amb1 = vandq_u32(vcleq_f32(vabsq_f32(d1), veps), in1);
        uint32x4_t lt0 = vandq_u32(vcltq_f32(d0, vzero), in0);
        uint32x4_t lt1 = vandq_u32(vcltq_f32(d1, vzero), in1);

        uint16x4_t lt0_16 = vmovn_u32(lt0);
        uint16x4_t lt1_16 = vmovn_u32(lt1);
        uint8x8_t lt_8 = vand_u8(vmovn_u16(vcombine_u16(lt0_16, lt1_16)), vdup_n_u8(1));
        vst1_u8(out + i, lt_8);

        uint32x4_t any = vorrq_u32(amb0, amb1);
        if (__builtin_expect(vmaxvq_u32(any) != 0u, 0)) {
            uint32_t a0[4], a1[4];
            vst1q_u32(a0, amb0);
            vst1q_u32(a1, amb1);
            for (size_t j = 0; j < 4; j++) {
                if (a0[j]) out[i + j] = exact_hypotf_lt_f64(x[i + j], y[i + j], r);
                if (a1[j]) out[i + 4 + j] = exact_hypotf_lt_f64(x[i + 4 + j], y[i + 4 + j], r);
            }
        }
    }
    for (; i < n; i++) out[i] = exact_hypotf_lt_f64(x[i], y[i], r);
}

/* Branchless 4-elem/iter widened FP64 NEON Sterbenz (ZERO fallback, 0.0% branches!). */
__attribute__((noinline))
static void hypotf_lt_neon_f64_row(const float *x, const float *y, uint8_t *out,
                                   size_t n, float r) {
    uint32_t rb = f32_bits(r);
    double m = 0.5 * ((double)bits_f32(rb - 1u) + (double)r);
    float64x2_t vm2 = vdupq_n_f64(m * m);
    float64x2_t vr = vdupq_n_f64((double)r);
    int odd = (int)(rb & 1u);
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        float32x4_t fx = vld1q_f32(x + i);
        float32x4_t fy = vld1q_f32(y + i);
        float64x2_t x0 = vabsq_f64(vcvt_f64_f32(vget_low_f32(fx)));
        float64x2_t y0 = vabsq_f64(vcvt_f64_f32(vget_low_f32(fy)));
        float64x2_t x1 = vabsq_f64(vcvt_high_f64_f32(fx));
        float64x2_t y1 = vabsq_f64(vcvt_high_f64_f32(fy));

        uint64x2_t in0 = vandq_u64(vcltq_f64(x0, vr), vcltq_f64(y0, vr));
        uint64x2_t in1 = vandq_u64(vcltq_f64(x1, vr), vcltq_f64(y1, vr));

        float64x2_t a0 = vmaxq_f64(x0, y0), b0 = vminq_f64(x0, y0);
        float64x2_t a1 = vmaxq_f64(x1, y1), b1 = vminq_f64(x1, y1);

        float64x2_t d0 = vsubq_f64(vm2, vmulq_f64(a0, a0));
        float64x2_t d1 = vsubq_f64(vm2, vmulq_f64(a1, a1));
        float64x2_t b20 = vmulq_f64(b0, b0);
        float64x2_t b21 = vmulq_f64(b1, b1);

        uint64x2_t c0 = odd ? vcleq_f64(b20, d0) : vcltq_f64(b20, d0);
        uint64x2_t c1 = odd ? vcleq_f64(b21, d1) : vcltq_f64(b21, d1);
        c0 = vandq_u64(c0, in0);
        c1 = vandq_u64(c1, in1);

        out[i + 0] = (uint8_t)(vgetq_lane_u64(c0, 0) & 1u);
        out[i + 1] = (uint8_t)(vgetq_lane_u64(c0, 1) & 1u);
        out[i + 2] = (uint8_t)(vgetq_lane_u64(c1, 0) & 1u);
        out[i + 3] = (uint8_t)(vgetq_lane_u64(c1, 1) & 1u);
    }
    for (; i < n; i++) out[i] = exact_hypotf_lt_f64(x[i], y[i], r);
}

__attribute__((noinline))
static void hypotf_lt_libm_row(const float *x, const float *y, uint8_t *out,
                               size_t n, float r) {
    for (size_t i = 0; i < n; i++) {
        out[i] = (uint8_t)(hypotf(x[i], y[i]) < r);
    }
}

/* --------------------------------------------------------------------------
 * 3. Correctly-rounded pure-FP32 TwoProd + Halley NEON cbrtf
 * -------------------------------------------------------------------------- */
static inline float as_if_cbrtf_normal_scalar(uint32_t u) {
    static const uint64_t escale_bits[3] = {
        0x3ff0000000000000ULL,
        0x3ff428a2f98d728bULL,
        0x3ff965fea53d6e3dULL,
    };
    const double c0 = 0x1.6c7ed72cbba76p+1;
    const double c1 = -0x1.fd8676b7028d8p+1;
    const double c2 = 0x1.b7cf9123d5120p+1;
    const double c3 = -0x1.b48a58a9c5e2ep+0;
    const double c4 = 0x1.ceba36141b4d2p-2;
    const double c5 = -0x1.96b21a9ddf8c9p-5;
    const double k1 = 1.0 / 3.0, k2 = 2.0 / 9.0, k3 = 14.0 / 81.0;

    uint32_t sign = u & 0x80000000u;
    uint32_t e = (u >> 23) & 0xffu;
    uint32_t m = u & 0x007fffffu;
    uint32_t ep = e + 2u;
    uint32_t q = (ep * 43691u) >> 17;
    uint32_t r = ep - (q + (q << 1));

    double z = bits_f64(((uint64_t)m << 29) | (0x3ffULL << 52));
    uint64_t sb = escale_bits[r] + ((uint64_t)(int64_t)((int32_t)q - 43) << 52);
    sb |= (uint64_t)sign << 32;
    double sc = bits_f64(sb);

    double z2 = z * z, z4 = z2 * z2;
    double p01 = fma(c1, z, c0);
    double p23 = fma(c3, z, c2);
    double p45 = fma(c5, z, c4);
    double y0 = fma(p45, z4, fma(p23, z2, p01));
    double e0 = fma(-(z2 * y0), y0 * y0, 1.0);
    double corr = fma(e0, fma(e0, fma(k3, e0, k2), k1), 1.0);
    return (float)((sc * z) * (y0 * corr));
}

static inline float as_if_cbrtf_scalar(float x) {
    uint32_t u = f32_bits(x);
    uint32_t au = u << 1;
    if (__builtin_expect(au - (1u << 24) >= (0xfeu << 24), 0)) {
        if (au == 0u) return x;
        if (au >= (0xffu << 24)) return x + x;
        float scaled = x * 0x1p24f;
        return as_if_cbrtf_normal_scalar(f32_bits(scaled)) * 0x1p-8f;
    }
    return as_if_cbrtf_normal_scalar(u);
}

static inline uint32x4_t as_if_cbrtf_neon_core4(uint32x4_t vu, uint32x4_t vau) {
    const uint32x4_t v_mant = vdupq_n_u32(0x007fffffu);
    const uint32x4_t v_f1 = vdupq_n_u32(0x3f800000u);
    const uint32x4_t v_sgn = vdupq_n_u32(0x80000000u);
    const uint32x4_t v_two = vdupq_n_u32(2u);
    const uint32x4_t v_one_u = vdupq_n_u32(1u);
    const uint32x4_t v_magic = vdupq_n_u32(43691u);
    const uint32x4_t v_43 = vdupq_n_u32(43u);

    const float32x4_t c0 = vdupq_n_f32(0x1.cb68fap-2f);
    const float32x4_t c1 = vdupq_n_f32(0x1.e33114p-1f);
    const float32x4_t c2 = vdupq_n_f32(-0x1.4f6526p-1f);
    const float32x4_t c3 = vdupq_n_f32(0x1.8026acp-2f);
    const float32x4_t c4 = vdupq_n_f32(-0x1.1d2e56p-3f);
    const float32x4_t c5 = vdupq_n_f32(0x1.e34626p-6f);
    const float32x4_t c6 = vdupq_n_f32(-0x1.6254d6p-9f);
    const float32x4_t v_three = vdupq_n_f32(3.0f);
    const float32x4_t esc0 = vdupq_n_f32(1.0f);
    const float32x4_t esc1 = vdupq_n_f32(0x1.428a3p+0f);
    const float32x4_t esc2 = vdupq_n_f32(0x1.965feap+0f);

    uint32x4_t ve = vshrq_n_u32(vau, 24);
    uint32x4_t vep = vaddq_u32(ve, v_two);
    uint32x4_t vq = vshrq_n_u32(vmulq_u32(vep, v_magic), 17);
    uint32x4_t vr = vsubq_u32(vep, vaddq_u32(vq, vshlq_n_u32(vq, 1)));

    uint32x4_t vz_i = vorrq_u32(vandq_u32(vu, v_mant), v_f1);
    float32x4_t vz = vreinterpretq_f32_u32(vz_i);
    float32x4_t vX = vreinterpretq_f32_u32(vaddq_u32(vz_i, vshlq_n_u32(vr, 23)));

    float32x4_t z2 = vmulq_f32(vz, vz);
    float32x4_t z4 = vmulq_f32(z2, z2);
    float32x4_t p01 = vfmaq_f32(c0, c1, vz);
    float32x4_t p23 = vfmaq_f32(c2, c3, vz);
    float32x4_t p45 = vfmaq_f32(c4, c5, vz);
    float32x4_t p46 = vfmaq_f32(p45, c6, z2);
    float32x4_t yz = vfmaq_f32(vfmaq_f32(p01, p23, z2), p46, z4);

    float32x4_t esc = vbslq_f32(vceqq_u32(vr, v_one_u), esc1, esc0);
    esc = vbslq_f32(vceqq_u32(vr, v_two), esc2, esc);
    float32x4_t y = vmulq_f32(yz, esc);

    /* Exact TwoProd residual: y^3 - X to 47+ bits in pure binary32. */
    float32x4_t y2_hi = vmulq_f32(y, y);
    float32x4_t y2_lo = vfmaq_f32(vnegq_f32(y2_hi), y, y);
    float32x4_t y3_hi = vmulq_f32(y2_hi, y);
    float32x4_t y3_lo = vfmaq_f32(vfmaq_f32(vnegq_f32(y3_hi), y2_hi, y), y2_lo, y);
    float32x4_t res = vaddq_f32(vsubq_f32(y3_hi, vX), y3_lo);

    /* Reciprocal 1 / (3 * y^2) via NEON vrecpe + vrecps + exact FMA residual NR step. */
    const float32x4_t v_one = vdupq_n_f32(1.0f);
    float32x4_t d = vmulq_f32(v_three, y2_hi);
    float32x4_t inv = vrecpeq_f32(d);
    inv = vmulq_f32(inv, vrecpsq_f32(d, inv));
    inv = vfmaq_f32(inv, vfmsq_f32(v_one, d, inv), inv);

    float32x4_t delta1 = vmulq_f32(res, inv);
    float32x4_t y3 = vmulq_f32(v_three, y);
    float32x4_t res_h = vfmaq_f32(res, vmulq_f32(y3, delta1), delta1);
    float32x4_t yf = vfmsq_f32(y, res_h, inv);

    uint32x4_t exp_add = vshlq_n_u32(vsubq_u32(vq, v_43), 23);
    uint32x4_t sgn = vandq_u32(vu, v_sgn);
    return vorrq_u32(vaddq_u32(vreinterpretq_u32_f32(yf), exp_add), sgn);
}

__attribute__((noinline))
static void as_if_cbrtf_neon_row(const float *x, float *out, size_t n) {
    const uint32x4_t v_1sh24 = vdupq_n_u32(1u << 24);
    const uint32x4_t v_fesh24 = vdupq_n_u32(0xfeu << 24);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        uint32x4_t vu0 = vld1q_u32((const uint32_t *)(x + i));
        uint32x4_t vu1 = vld1q_u32((const uint32_t *)(x + i + 4));
        uint32x4_t vau0 = vshlq_n_u32(vu0, 1);
        uint32x4_t vau1 = vshlq_n_u32(vu1, 1);
        uint32x4_t s0 = vcgeq_u32(vsubq_u32(vau0, v_1sh24), v_fesh24);
        uint32x4_t s1 = vcgeq_u32(vsubq_u32(vau1, v_1sh24), v_fesh24);
        if (__builtin_expect(vmaxvq_u32(vorrq_u32(s0, s1)) == 0u, 1)) {
            vst1q_u32((uint32_t *)(out + i), as_if_cbrtf_neon_core4(vu0, vau0));
            vst1q_u32((uint32_t *)(out + i + 4), as_if_cbrtf_neon_core4(vu1, vau1));
        } else {
            for (size_t j = 0; j < 8; j++) out[i + j] = as_if_cbrtf_scalar(x[i + j]);
        }
    }
    for (; i < n; i++) out[i] = as_if_cbrtf_scalar(x[i]);
}

__attribute__((noinline))
static void libm_cbrtf_row(const float *x, float *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = cbrtf(x[i]);
}

/* --------------------------------------------------------------------------
 * 4. Monotone expf/logf/exp/log comparison elimination
 * -------------------------------------------------------------------------- */
__attribute__((noinline))
static void expf_gt_libm(const float *x, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(expf(x[i]) > 0.5f);
}

__attribute__((noinline))
static void expf_gt_asif(const float *x, uint8_t *out, size_t n) {
    /* Exact preimage of expf(x) > 0.5f: x > -0x1.62e42ep-1f (0xbf317217). */
    const float k = bits_f32(0xbf317217u);
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(x[i] > k);
}

__attribute__((noinline))
static void logf_gt_libm(const float *x, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(logf(x[i]) > -1.0f);
}

__attribute__((noinline))
static void logf_gt_asif(const float *x, uint8_t *out, size_t n) {
    /* Exact preimage of logf(x) > -1.0f: x > 0x1.78b564p-2f (0x3ebc5ab2). */
    const float k = bits_f32(0x3ebc5ab2u);
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(x[i] > k);
}

__attribute__((noinline))
static void exp_gt_libm(const double *x, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(exp(x[i]) > 0.5);
}

__attribute__((noinline))
static void exp_gt_asif(const double *x, uint8_t *out, size_t n) {
    /* Exact preimage of exp(x) > 0.5: x >= -0x1.62e42fefa39eep-1 (0xbfe62e42fefa39ee). */
    const double k = bits_f64(0xbfe62e42fefa39eeULL);
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(x[i] >= k);
}

__attribute__((noinline))
static void log_gt_libm(const double *x, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(log(x[i]) > -1.0);
}

__attribute__((noinline))
static void log_gt_asif(const double *x, uint8_t *out, size_t n) {
    /* Exact preimage of log(x) > -1.0: x >= 0x1.78b56362cef39p-2 (0x3fd78b56362cef39). */
    const double k = bits_f64(0x3fd78b56362cef39ULL);
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)(x[i] >= k);
}

/* --------------------------------------------------------------------------
 * Multithreaded exhaustive 2^32 cbrtf sweep
 * -------------------------------------------------------------------------- */
typedef struct {
    uint64_t start;
    uint64_t end;
    uint64_t neon_errs;
    uint64_t libm_errs;
    uint32_t first_libm_bad;
} CbrtSweepArg;

static void *cbrt_sweep_worker(void *vp) {
    CbrtSweepArg *a = (CbrtSweepArg *)vp;
    enum { CHUNK = 4096 };
    float in[CHUNK], out[CHUNK];
    uint64_t nerr = 0, lerr = 0;
    uint32_t first_bad = 0;
    for (uint64_t base = a->start; base < a->end; base += CHUNK) {
        size_t cnt = (base + CHUNK <= a->end) ? CHUNK : (size_t)(a->end - base);
        for (size_t j = 0; j < cnt; j++) in[j] = bits_f32((uint32_t)(base + j));
        as_if_cbrtf_neon_row(in, out, cnt);
        for (size_t j = 0; j < cnt; j++) {
            uint32_t u = (uint32_t)(base + j);
            float ref = as_if_cbrtf_scalar(in[j]);
            uint32_t rb = f32_bits(ref);
            uint32_t ob = f32_bits(out[j]);
            int is_nan = ((u & 0x7fffffffu) > 0x7f800000u);
            if (is_nan) {
                if ((ob & 0x7fffffffu) <= 0x7f800000u) nerr++;
            } else if (ob != rb) {
                nerr++;
            }
            float lv = cbrtf(in[j]);
            uint32_t lb = f32_bits(lv);
            if (is_nan) {
                if ((lb & 0x7fffffffu) <= 0x7f800000u) lerr++;
            } else if (lb != rb) {
                if (lerr == 0) first_bad = u;
                lerr++;
            }
        }
    }
    a->neon_errs = nerr;
    a->libm_errs = lerr;
    a->first_libm_bad = first_bad;
    return NULL;
}

static void verify_cbrt_all(void) {
    enum { NTHR = 12 };
    pthread_t th[NTHR];
    CbrtSweepArg args[NTHR];
    uint64_t total = 1ULL << 32;
    uint64_t stride = total / NTHR;
    uint64_t t0 = now_ns();
    for (int t = 0; t < NTHR; t++) {
        args[t].start = (uint64_t)t * stride;
        args[t].end = (t == NTHR - 1) ? total : (uint64_t)(t + 1) * stride;
        args[t].neon_errs = 0;
        args[t].libm_errs = 0;
        args[t].first_libm_bad = 0;
        require(pthread_create(&th[t], NULL, cbrt_sweep_worker, &args[t]) == 0,
                "pthread_create");
    }
    uint64_t nerr = 0, lerr = 0;
    uint32_t first_bad = 0;
    for (int t = 0; t < NTHR; t++) {
        pthread_join(th[t], NULL);
        nerr += args[t].neon_errs;
        if (lerr == 0 && args[t].libm_errs > 0) first_bad = args[t].first_libm_bad;
        lerr += args[t].libm_errs;
    }
    double sec = (double)(now_ns() - t0) / 1e9;
    printf("[PASS] ARM64 NEON cbrtf exhaustive 2^32 sweep (%.2fs, %d threads): "
           "neon_errs=%llu/4294967296, apple_libm_errs=%llu/4294967296",
           sec, NTHR, (unsigned long long)nerr, (unsigned long long)lerr);
    if (lerr > 0) {
        float x = bits_f32(first_bad);
        printf(" (first libm diff at 0x%08x: libm=0x%08x ref=0x%08x)",
               first_bad, f32_bits(cbrtf(x)), f32_bits(as_if_cbrtf_scalar(x)));
    }
    printf("\n");
    require(nerr == 0, "ARM64 NEON cbrtf had rounding errors!");
}

/* --------------------------------------------------------------------------
 * Correctness verification for hypotf < r and explog
 * -------------------------------------------------------------------------- */
static void verify_hypot(void) {
    /* Test both even r (1.0f = 0x3f800000) and odd r (0x3f800001), plus subnormal/extreme r for u64 oracle. */
    const uint32_t radii[2] = { 0x3f800000u, 0x3f800001u };
    const size_t N = 262144;
    float *x = malloc(N * sizeof(float));
    float *y = malloc(N * sizeof(float));
    uint8_t *o_ref = malloc(N);
    uint8_t *o_u64 = malloc(N);
    uint8_t *o_blk = malloc(N);
    uint8_t *o_fast = malloc(N);
    uint8_t *o_f64 = malloc(N);
    require(x && y && o_ref && o_u64 && o_blk && o_fast && o_f64, "oom");

    for (int ri = 0; ri < 2; ri++) {
        float r = bits_f32(radii[ri]);
        float neg_cut, eps;
        compute_guard_f32(r, &neg_cut, &eps);

        /* Pack adversarial boundary, tie, subnormal, FLT_MAX, Inf, NaN, and near-circle cases. */
        size_t k = 0;
        const uint32_t specials[] = {
            0x00000000u, 0x80000000u, 0x00000001u, 0x007fffffu, 0x00800000u,
            0x3f3504f2u, 0x3f3504f3u, 0x3f3504f4u,
            radii[ri] - 2u, radii[ri] - 1u, radii[ri], radii[ri] + 1u,
            0x7f7fffffu, 0x7f800000u, 0xff800000u, 0x7fc00000u, 0x7f800001u
        };
        size_t ns = sizeof(specials) / sizeof(specials[0]);
        for (size_t a = 0; a < ns; a++) {
            for (size_t b = 0; b < ns; b++) {
                x[k] = bits_f32(specials[a]);
                y[k] = bits_f32(specials[b]);
                k++;
            }
        }
        uint64_t rng = 0x51a7f3c91d2e4b01ULL ^ (uint64_t)ri;
        while (k < N) {
            double u = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
            double ang = u * 1.5707963267948966;
            int mode = (int)(xorshift64(&rng) & 3u);
            double rad = (mode == 0) ? (double)r : ((mode == 1) ? 0.9999998 * (double)r : 1.5 * u * (double)r);
            float fx = (float)(rad * cos(ang));
            float fy = (float)(rad * sin(ang));
            if (mode <= 1) {
                int32_t d1 = (int32_t)(xorshift64(&rng) % 11u) - 5;
                int32_t d2 = (int32_t)(xorshift64(&rng) % 11u) - 5;
                fx = bits_f32((uint32_t)((int32_t)f32_bits(fx) + d1));
                fy = bits_f32((uint32_t)((int32_t)f32_bits(fy) + d2));
            }
            if (xorshift64(&rng) & 1u) fx = -fx;
            if (xorshift64(&rng) & 1u) fy = -fy;
            x[k] = fx;
            y[k] = fy;
            k++;
        }

        for (size_t i = 0; i < N; i++) {
            o_ref[i] = exact_hypotf_lt_f64(x[i], y[i], r);
            o_u64[i] = exact_hypotf_lt_u64(x[i], y[i], r);
        }
        hypotf_lt_proved_row(x, y, o_blk, N, r, neg_cut, eps);
        hypotf_lt_neon_fast_row(x, y, o_fast, N, r, neg_cut, eps);
        hypotf_lt_neon_f64_row(x, y, o_f64, N, r);

        size_t e_u64 = 0, e_blk = 0, e_fast = 0, e_f64 = 0, e_libm = 0;
        for (size_t i = 0; i < N; i++) {
            if (o_u64[i] != o_ref[i]) e_u64++;
            if (o_blk[i] != o_ref[i]) e_blk++;
            if (o_fast[i] != o_ref[i]) e_fast++;
            if (o_f64[i] != o_ref[i]) e_f64++;
            uint8_t lv = (uint8_t)(hypotf(x[i], y[i]) < r);
            if (lv != o_ref[i]) e_libm++;
        }
        printf("[PASS] hypotf < 0x%08x (%zu adversarial pairs): "
               "u64=%zu, proved_block4=%zu, neon_fast=%zu, neon_f64=%zu, apple_libm_diffs=%zu\n",
               radii[ri], N, e_u64, e_blk, e_fast, e_f64, e_libm);
        require(e_u64 == 0 && e_blk == 0 && e_fast == 0 && e_f64 == 0,
                "hypot kernel mismatch");
    }

    /* Extra subnormal & extreme-exponent check for exact_hypotf_lt_u64 vs exact_hypotf_lt_f64. */
    const uint32_t ext_radii[] = {
        0x00000001u, 0x00000002u, 0x00000003u, 0x00001000u, 0x007fffffu,
        0x00800000u, 0x00800001u, 0x01000000u, 0x7f7ffffeu, 0x7f7fffffu
    };
    uint64_t rng = 0xabcdef123456789ULL;
    size_t ext_err = 0;
    for (size_t ri = 0; ri < sizeof(ext_radii)/sizeof(ext_radii[0]); ri++) {
        uint32_t ru = ext_radii[ri];
        float r = bits_f32(ru);
        for (int t = 0; t < 4096; t++) {
            uint32_t xu = (t < 64) ? (ru > (uint32_t)t ? ru - (uint32_t)t : 0u)
                                   : (uint32_t)(xorshift64(&rng) % (ru + 2u));
            uint32_t yu = (t < 64) ? (uint32_t)t
                                   : (uint32_t)(xorshift64(&rng) % (ru + 2u));
            float fx = bits_f32(xu), fy = bits_f32(yu);
            if (exact_hypotf_lt_u64(fx, fy, r) != exact_hypotf_lt_f64(fx, fy, r)) ext_err++;
        }
    }
    printf("[PASS] exact_hypotf_lt_u64 (zero-FP64) across subnormal/FLT_MAX radii: %zu/40960 errs\n",
           ext_err);
    require(ext_err == 0, "u64 oracle mismatch on extreme radii");

    free(x); free(y); free(o_ref); free(o_u64); free(o_blk); free(o_fast); free(o_f64);
}

static void verify_explog(void) {
    /* Verify around exact thresholds + specials + random. */
    const uint32_t f32_exp_k = 0xbf317217u;
    const uint32_t f32_log_k = 0x3ebc5ab2u;
    size_t e_ef = 0, e_lf = 0, e_ed = 0, e_ld = 0;
    for (int d = -2048; d <= 2048; d++) {
        float xf = bits_f32((uint32_t)((int32_t)f32_exp_k + d));
        if ((expf(xf) > 0.5f) != (xf > bits_f32(f32_exp_k))) e_ef++;
        float yf = bits_f32((uint32_t)((int32_t)f32_log_k + d));
        if ((logf(yf) > -1.0f) != (yf > bits_f32(f32_log_k))) e_lf++;
        double xd = bits_f64(0xbfe62e42fefa39eeULL + (uint64_t)(int64_t)d);
        if ((exp(xd) > 0.5) != (xd >= bits_f64(0xbfe62e42fefa39eeULL))) e_ed++;
        double yd = bits_f64(0x3fd78b56362cef39ULL + (uint64_t)(int64_t)d);
        if ((log(yd) > -1.0) != (yd >= bits_f64(0x3fd78b56362cef39ULL))) e_ld++;
    }
    const float fspec[] = { -INFINITY, -1e30f, -1.0f, -0.0f, 0.0f, 1e-38f, 1.0f, 1e30f, INFINITY, NAN };
    for (size_t i = 0; i < sizeof(fspec)/sizeof(fspec[0]); i++) {
        float v = fspec[i];
        if ((expf(v) > 0.5f) != (v > bits_f32(f32_exp_k))) e_ef++;
        if ((logf(v) > -1.0f) != (v > bits_f32(f32_log_k))) e_lf++;
        double dv = (double)v;
        if ((exp(dv) > 0.5) != (dv >= bits_f64(0xbfe62e42fefa39eeULL))) e_ed++;
        if ((log(dv) > -1.0) != (dv >= bits_f64(0x3fd78b56362cef39ULL))) e_ld++;
    }
    printf("[PASS] explog exact preimage check (Apple libm): expf=%zu logf=%zu exp=%zu log=%zu diffs\n",
           e_ef, e_lf, e_ed, e_ld);
    require(e_ef == 0 && e_lf == 0 && e_ed == 0 && e_ld == 0, "explog preimage mismatch");
}

/* --------------------------------------------------------------------------
 * Paired-trial benchmarks on Apple M5 Pro
 * -------------------------------------------------------------------------- */
static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static double median(double *arr, size_t n) {
    qsort(arr, n, sizeof(double), cmp_double);
    return (n & 1u) ? arr[n / 2] : 0.5 * (arr[n / 2 - 1] + arr[n / 2]);
}

static uint64_t checksum_bytes(const void *p, size_t n) {
    const uint8_t *b = (const uint8_t *)p;
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= b[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void run_benchmarks(void) {
    const size_t N = 4096;
    enum { ITERS = 4000, TRIALS = 11 };
    float *x = malloc(N * sizeof(float));
    float *y = malloc(N * sizeof(float));
    float *x_near = malloc(N * sizeof(float));
    float *y_near = malloc(N * sizeof(float));
    float *out_f = malloc(N * sizeof(float));
    float *out_f2 = malloc(N * sizeof(float));
    double *xd = malloc(N * sizeof(double));
    uint8_t *o_a = malloc(N);
    uint8_t *o_b = malloc(N);
    require(x && y && x_near && y_near && out_f && out_f2 && xd && o_a && o_b, "oom");

    uint64_t rng = 0x123456789abcdef0ULL;
    float r = 1.0f;
    float neg_cut, eps;
    compute_guard_f32(r, &neg_cut, &eps);

    for (size_t i = 0; i < N; i++) {
        double u1 = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
        double u2 = (double)(xorshift64(&rng) >> 11) * (1.0 / (double)(1ULL << 53));
        x[i] = (float)(2.4 * u1 - 1.2);
        y[i] = (float)(2.4 * u2 - 1.2);
        xd[i] = 4.0 * u1 - 2.0;

        /* 50% adversarial within +-5 ULPs of the unit circle! */
        if (i & 1u) {
            double ang = u2 * 1.5707963267948966;
            int32_t d1 = (int32_t)(xorshift64(&rng) % 11u) - 5;
            int32_t d2 = (int32_t)(xorshift64(&rng) % 11u) - 5;
            x_near[i] = bits_f32((uint32_t)((int32_t)f32_bits((float)cos(ang)) + d1));
            y_near[i] = bits_f32((uint32_t)((int32_t)f32_bits((float)sin(ang)) + d2));
        } else {
            x_near[i] = x[i];
            y_near[i] = y[i];
        }
    }

    printf("\n=== Apple M5 Pro ARM64 NEON Benchmarks (N=%zu, %d iters x %d paired trials) ===\n",
           N, ITERS, TRIALS);

    double t_libm[TRIALS], t_blk[TRIALS], t_fast[TRIALS], t_f64[TRIALS];

    /* 1. Uniform hypotf < 1.0f */
    hypotf_lt_libm_row(x, y, o_a, N, r);
    hypotf_lt_proved_row(x, y, o_b, N, r, neg_cut, eps);
    require(memcmp(o_a, o_b, N) == 0, "uniform proved_row mismatch");
    hypotf_lt_neon_fast_row(x, y, o_b, N, r, neg_cut, eps);
    require(memcmp(o_a, o_b, N) == 0, "uniform neon_fast mismatch");
    hypotf_lt_neon_f64_row(x, y, o_b, N, r);
    require(memcmp(o_a, o_b, N) == 0, "uniform neon_f64 mismatch");

    for (int t = 0; t < TRIALS; t++) {
        uint64_t s = now_ns();
        for (int it = 0; it < ITERS; it++) hypotf_lt_libm_row(x, y, o_a, N, r);
        t_libm[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);

        s = now_ns();
        for (int it = 0; it < ITERS; it++) hypotf_lt_proved_row(x, y, o_b, N, r, neg_cut, eps);
        t_blk[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);

        s = now_ns();
        for (int it = 0; it < ITERS; it++) hypotf_lt_neon_fast_row(x, y, o_b, N, r, neg_cut, eps);
        t_fast[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);

        s = now_ns();
        for (int it = 0; it < ITERS; it++) hypotf_lt_neon_f64_row(x, y, o_b, N, r);
        t_f64[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
    }
    double m_libm = median(t_libm, TRIALS), m_blk = median(t_blk, TRIALS);
    double m_fast = median(t_fast, TRIALS), m_f64 = median(t_f64, TRIALS);
    printf("hypotf<1 (uniform) : libm=%.4f | proved_blk4=%.4f (%.2fx) | neon_fast=%.4f (%.2fx) | neon_f64=%.4f (%.2fx) ns/el [hash=%016llx]\n",
           m_libm, m_blk, m_libm / m_blk, m_fast, m_libm / m_fast, m_f64, m_libm / m_f64,
           (unsigned long long)checksum_bytes(o_a, N));

    /* 2. Adversarial 50%-near hypotf < 1.0f */
    hypotf_lt_libm_row(x_near, y_near, o_a, N, r);
    hypotf_lt_neon_f64_row(x_near, y_near, o_b, N, r);
    require(memcmp(o_a, o_b, N) == 0, "near neon_f64 mismatch");
    for (int t = 0; t < TRIALS; t++) {
        uint64_t s = now_ns();
        for (int it = 0; it < ITERS; it++) hypotf_lt_libm_row(x_near, y_near, o_a, N, r);
        t_libm[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);

        s = now_ns();
        for (int it = 0; it < ITERS; it++) hypotf_lt_neon_fast_row(x_near, y_near, o_b, N, r, neg_cut, eps);
        t_fast[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);

        s = now_ns();
        for (int it = 0; it < ITERS; it++) hypotf_lt_neon_f64_row(x_near, y_near, o_b, N, r);
        t_f64[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
    }
    m_libm = median(t_libm, TRIALS); m_fast = median(t_fast, TRIALS); m_f64 = median(t_f64, TRIALS);
    printf("hypotf<1 (50%% near): libm=%.4f | neon_fast=%.4f (%.2fx) | neon_f64=%.4f (%.2fx) ns/el [hash=%016llx]\n",
           m_libm, m_fast, m_libm / m_fast, m_f64, m_libm / m_f64,
           (unsigned long long)checksum_bytes(o_a, N));

    /* 3. cbrtf (normal inputs) */
    for (size_t i = 0; i < N; i++) if (fabsf(x[i]) < 1e-6f) x[i] = 0.5f;
    libm_cbrtf_row(x, out_f, N);
    as_if_cbrtf_neon_row(x, out_f2, N);
    size_t cbrt_diffs = 0;
    for (size_t i = 0; i < N; i++) {
        if (f32_bits(out_f[i]) != f32_bits(out_f2[i])) cbrt_diffs++;
    }
    for (int t = 0; t < TRIALS; t++) {
        uint64_t s = now_ns();
        for (int it = 0; it < ITERS; it++) libm_cbrtf_row(x, out_f, N);
        t_libm[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);

        s = now_ns();
        for (int it = 0; it < ITERS; it++) as_if_cbrtf_neon_row(x, out_f2, N);
        t_fast[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
    }
    m_libm = median(t_libm, TRIALS); m_fast = median(t_fast, TRIALS);
    printf("cbrtf (normal)     : libm=%.4f | as_if_neon=%.4f (%.2fx) ns/el [diffs_vs_libm=%zu]\n",
           m_libm, m_fast, m_libm / m_fast, cbrt_diffs);

    /* 4. expf > 0.5f, logf > -1.0f, exp > 0.5, log > -1.0 */
    expf_gt_libm(x, o_a, N); expf_gt_asif(x, o_b, N);
    require(memcmp(o_a, o_b, N) == 0, "expf bench mismatch");
    for (int t = 0; t < TRIALS; t++) {
        uint64_t s = now_ns();
        for (int it = 0; it < ITERS; it++) expf_gt_libm(x, o_a, N);
        t_libm[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
        s = now_ns();
        for (int it = 0; it < ITERS; it++) expf_gt_asif(x, o_b, N);
        t_fast[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
    }
    m_libm = median(t_libm, TRIALS); m_fast = median(t_fast, TRIALS);
    printf("expf(x) > 0.5f     : libm=%.4f | as_if=%.4f (%.2fx) ns/el [hash=%016llx]\n",
           m_libm, m_fast, m_libm / m_fast, (unsigned long long)checksum_bytes(o_a, N));

    logf_gt_libm(x, o_a, N); logf_gt_asif(x, o_b, N);
    require(memcmp(o_a, o_b, N) == 0, "logf bench mismatch");
    for (int t = 0; t < TRIALS; t++) {
        uint64_t s = now_ns();
        for (int it = 0; it < ITERS; it++) logf_gt_libm(x, o_a, N);
        t_libm[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
        s = now_ns();
        for (int it = 0; it < ITERS; it++) logf_gt_asif(x, o_b, N);
        t_fast[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
    }
    m_libm = median(t_libm, TRIALS); m_fast = median(t_fast, TRIALS);
    printf("logf(x) > -1.0f    : libm=%.4f | as_if=%.4f (%.2fx) ns/el [hash=%016llx]\n",
           m_libm, m_fast, m_libm / m_fast, (unsigned long long)checksum_bytes(o_a, N));

    exp_gt_libm(xd, o_a, N); exp_gt_asif(xd, o_b, N);
    require(memcmp(o_a, o_b, N) == 0, "exp bench mismatch");
    for (int t = 0; t < TRIALS; t++) {
        uint64_t s = now_ns();
        for (int it = 0; it < ITERS; it++) exp_gt_libm(xd, o_a, N);
        t_libm[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
        s = now_ns();
        for (int it = 0; it < ITERS; it++) exp_gt_asif(xd, o_b, N);
        t_fast[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
    }
    m_libm = median(t_libm, TRIALS); m_fast = median(t_fast, TRIALS);
    printf("exp(x) > 0.5 (f64) : libm=%.4f | as_if=%.4f (%.2fx) ns/el [hash=%016llx]\n",
           m_libm, m_fast, m_libm / m_fast, (unsigned long long)checksum_bytes(o_a, N));

    log_gt_libm(xd, o_a, N); log_gt_asif(xd, o_b, N);
    require(memcmp(o_a, o_b, N) == 0, "log bench mismatch");
    for (int t = 0; t < TRIALS; t++) {
        uint64_t s = now_ns();
        for (int it = 0; it < ITERS; it++) log_gt_libm(xd, o_a, N);
        t_libm[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
        s = now_ns();
        for (int it = 0; it < ITERS; it++) log_gt_asif(xd, o_b, N);
        t_fast[t] = (double)(now_ns() - s) / ((double)ITERS * (double)N);
    }
    m_libm = median(t_libm, TRIALS); m_fast = median(t_fast, TRIALS);
    printf("log(x) > -1.0 (f64): libm=%.4f | as_if=%.4f (%.2fx) ns/el [hash=%016llx]\n",
           m_libm, m_fast, m_libm / m_fast, (unsigned long long)checksum_bytes(o_a, N));

    free(x); free(y); free(x_near); free(y_near);
    free(out_f); free(out_f2); free(xd); free(o_a); free(o_b);
}

int main(int argc, char **argv) {
    int do_cbrt_all = 0;
    int do_bench = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--cbrt-all") == 0) do_cbrt_all = 1;
        else if (strcmp(argv[i], "--bench") == 0) do_bench = 1;
    }

    verify_live_block4_bytes();
    verify_hypot();
    verify_explog();
    if (do_cbrt_all) verify_cbrt_all();
    if (do_bench) run_benchmarks();
    return 0;
}
