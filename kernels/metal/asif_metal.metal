/* Apple Silicon Metal 4 compute kernels for As-If verified numerical operations.
 *
 * All kernels are 100% pure binary32 + integer (ZERO FP64, since Apple Metal
 * GPUs do not implement binary64 hardware!) and are compiled with
 * MTLMathModeSafe + MTLMathFloatingPointFunctionsPrecise:
 *
 *   1. `cbrtf_cr_kernel` / `cbrtf_base_kernel`:
 *      Pure-FP32 TwoProd + Halley correctly-rounded cbrtf(x) with integer `clz`
 *      subnormal normalization (immune to GPU FTZ). Tested across ALL 2^32
 *      binary32 bit patterns on Apple M5 Pro 20-core GPU!
 *
 *   2. `hypot_lt_asif_kernel` / `hypot_pair_asif_kernel` vs `length(float2)`
 *      and IEEE scaled FP32 `a * sqrt(1 + (b/a)^2)`:
 *      Pure-FP32 2-FMA guarded fast path + hardware `simd_any(amb)` skip +
 *      ZERO-FP64 exact 64-bit integer Sterbenz midpoint fallback. Covers ALL
 *      finite binary32 (x, y, r), even and odd r, subnormals, FLT_MAX, +-Inf, NaN.
 *
 *   3. `explog_asif_kernel` vs `explog_base_kernel`:
 *      Exact single-fcmp preimage elimination for `exp(v) > 0.5f` and
 *      `log(v) > -1.0f` vs Apple Metal hardware `exp`/`log` SFU.
 */
#include <metal_stdlib>
using namespace metal;

struct CbrtParams {
    uint n;
    uint base;
    uint mode; /* 0 = generate (base + tid), 1 = read src[tid], 2 = 64-iter compute bench */
};

struct HypotParams {
    uint n;
    uint k_iters;
    float r;
    float neg_cut;
    float eps;
    uint r_bits;
};

struct ExpLogParams {
    uint n;
    uint k_iters;
    float exp_k;
    float log_k;
};

/* --------------------------------------------------------------------------
 * Bit-exact IEEE-754 RNE FP32 -> BF16 (AsIf.BF16.biasShift_eq_spec)
 * vs Apple Metal 3.1+/4 native `bfloat` hardware conversion across ALL 2^32!
 * -------------------------------------------------------------------------- */
static inline uint bf16_asif_u32(uint x) {
    uint hi = x >> 16;
    uint odd = hi & 1u;
    uint rounded = (x + 0x7fffu + odd) >> 16;
    uint mag = x & 0x7fffffffu;
    return (mag > 0x7f800000u) ? (hi | 0x40u) : rounded;
}

kernel void bf16_asif_kernel(
    device const uint *src [[buffer(0)]],
    device uint *dst [[buffer(1)]],
    constant CbrtParams &p [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    if (p.mode == 2u) {
        uint u = src[tid];
        uint acc = 0u;
        for (uint it = 0u; it < 64u; it++) {
            uint r = bf16_asif_u32(u);
            acc ^= r;
            u += 0x00010001u;
        }
        dst[tid] = acc;
        return;
    }
    uint u = (p.mode == 0u) ? (p.base + tid) : src[tid];
    dst[tid] = bf16_asif_u32(u);
}

kernel void bf16_hw_kernel(
    device const uint *src [[buffer(0)]],
    device uint *dst [[buffer(1)]],
    constant CbrtParams &p [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    if (p.mode == 2u) {
        uint u = src[tid];
        uint acc = 0u;
        for (uint it = 0u; it < 64u; it++) {
            uint r = uint(as_type<ushort>(bfloat(as_type<float>(u))));
            acc ^= r;
            u += 0x00010001u;
        }
        dst[tid] = acc;
        return;
    }
    uint u = (p.mode == 0u) ? (p.base + tid) : src[tid];
    dst[tid] = uint(as_type<ushort>(bfloat(as_type<float>(u))));
}

/* --------------------------------------------------------------------------
 * Pure-FP32 TwoProd + Halley correctly-rounded cbrtf core (zero FP64)
 * -------------------------------------------------------------------------- */
static inline uint cbrtf_normal_core(uint u, uint au) {
    uint e = au >> 24;
    uint ep = e + 2u;
    uint q = (ep * 43691u) >> 17;
    uint r = ep - (q + (q << 1));

    uint zi = (u & 0x007fffffu) | 0x3f800000u;
    float z = as_type<float>(zi);
    float X = as_type<float>(zi + (r << 23));

    float z2 = z * z;
    float z4 = z2 * z2;
    float p01 = fma(0x1.e33114p-1f, z, 0x1.cb68fap-2f);
    float p23 = fma(0x1.8026acp-2f, z, -0x1.4f6526p-1f);
    float p45 = fma(0x1.e34626p-6f, z, -0x1.1d2e56p-3f);
    float p46 = fma(-0x1.6254d6p-9f, z2, p45);
    float yz = fma(p46, z4, fma(p23, z2, p01));
    float esc = (r == 0u) ? 1.0f : ((r == 1u) ? 0x1.428a3p+0f : 0x1.965feap+0f);
    float y = yz * esc;

    float y2_hi = y * y;
    float y2_lo = fma(y, y, -y2_hi);
    float y3_hi = y2_hi * y;
    float y3_lo = fma(y2_lo, y, fma(y2_hi, y, -y3_hi));
    float res = (y3_hi - X) + y3_lo;

    float d = 3.0f * y2_hi;
    float inv = 1.0f / d;
    float delta1 = res * inv;
    float res_h = fma((3.0f * y) * delta1, delta1, res);
    float yf = fma(-res_h, inv, y);

    uint exp_add = (q - 43u) << 23;
    uint sgn = u & 0x80000000u;
    return (as_type<uint>(yf) + exp_add) | sgn;
}

static inline uint cbrtf_cr_u32(uint u) {
    uint au = u << 1;
    if ((au - 0x01000000u) >= 0xfe000000u) {
        if (au == 0u) return u; /* +-0 */
        if (au >= 0xff000000u) {
            float xf = as_type<float>(u);
            return as_type<uint>(xf + xf); /* +-Inf, quietens sNaN */
        }
        /* Subnormal: normalize purely in integer via clz (FTZ-proof!), scale = 2^24. */
        uint mag = u & 0x007fffffu;
        uint msb = 31u - clz(mag);
        uint sh = 23u - msb;
        uint exp_s = 25u - sh;
        uint m_s = (mag << sh) & 0x007fffffu;
        uint us = (u & 0x80000000u) | (exp_s << 23) | m_s;
        uint out_s = cbrtf_normal_core(us, us << 1);
        return as_type<uint>(as_type<float>(out_s) * 0.00390625f);
    }
    return cbrtf_normal_core(u, au);
}

kernel void cbrtf_cr_kernel(
    device const uint *src [[buffer(0)]],
    device uint *dst [[buffer(1)]],
    constant CbrtParams &p [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    if (p.mode == 2u) {
        /* 64-iter compute-bound loop (no DRAM bottleneck). */
        uint u = src[tid];
        uint acc = 0u;
        for (uint it = 0u; it < 64u; it++) {
            uint r = cbrtf_cr_u32(u);
            acc ^= r;
            u = (u & 0x807fffffu) | (((((u >> 23) + 1u) & 0x7fu) + 64u) << 23);
        }
        dst[tid] = acc;
        return;
    }
    uint u = (p.mode == 0u) ? (p.base + tid) : src[tid];
    dst[tid] = cbrtf_cr_u32(u);
}

kernel void cbrtf_base_kernel(
    device const uint *src [[buffer(0)]],
    device uint *dst [[buffer(1)]],
    constant CbrtParams &p [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    if (p.mode == 2u) {
        uint u = src[tid];
        uint acc = 0u;
        for (uint it = 0u; it < 64u; it++) {
            float x = as_type<float>(u);
            float r = copysign(exp2(log2(fabs(x)) * (1.0f / 3.0f)), x);
            acc ^= as_type<uint>(r);
            u = (u & 0x807fffffu) | (((((u >> 23) + 1u) & 0x7fu) + 64u) << 23);
        }
        dst[tid] = acc;
        return;
    }
    uint u = (p.mode == 0u) ? (p.base + tid) : src[tid];
    float x = as_type<float>(u);
    float r = (x == 0.0f || isinf(x) || isnan(x))
                  ? (x + x)
                  : copysign(exp2(log2(fabs(x)) * (1.0f / 3.0f)), x);
    dst[tid] = as_type<uint>(r);
}

/* --------------------------------------------------------------------------
 * Zero-FP64 exact uint64_t Sterbenz midpoint oracle for hypotf(x, y) < r
 * Exact for ALL 2^96 binary32 (x, y, r), even/odd r, subnormals, FLT_MAX, Inf, NaN.
 * -------------------------------------------------------------------------- */
static inline uint exact_hypotf_lt_u64(float x, float y, uint ru) {
    if ((ru & 0x80000000u) != 0u || ru == 0u || ru >= 0x7f800000u) return 0u;
    uint xu = as_type<uint>(x) & 0x7fffffffu;
    uint yu = as_type<uint>(y) & 0x7fffffffu;
    uint au = max(xu, yu);
    uint bu = min(xu, yu);
    if (au >= ru) return 0u;
    if (au == 0u) return 1u;

    uint re = ru >> 23;
    uint rm = ru & 0x007fffffu;
    ulong Mm;
    int em;
    if (re > 1u && rm == 0u) {
        Mm = 0x1ffffffUL;
        em = int(re) - 152;
    } else if (re == 0u) {
        Mm = ulong(2u * rm - 1u);
        em = -150;
    } else {
        uint Mr = 0x800000u | rm;
        Mm = ulong(2u * Mr - 1u);
        em = int(re) - 151;
    }

    uint ae = au >> 23;
    uint am = au & 0x007fffffu;
    uint Ma = (ae == 0u) ? am : (0x800000u | am);
    int ea = (ae == 0u) ? -149 : (int(ae) - 150);
    if (ea < em) return 1u;

    ulong A = ulong(Ma) << uint(ea - em);
    ulong M2 = Mm * Mm;
    ulong A2 = A * A;
    if (A2 > M2) return 0u;
    if (A2 == M2) return ((bu == 0u) && ((ru & 1u) != 0u)) ? 1u : 0u;
    ulong D = M2 - A2;
    if (bu == 0u) return 1u;

    uint be = bu >> 23;
    uint bm = bu & 0x007fffffu;
    uint Mb = (be == 0u) ? bm : (0x800000u | bm);
    int eb = (be == 0u) ? -149 : (int(be) - 150);
    bool odd = (ru & 1u) != 0u;

    if (eb >= em) {
        ulong B = ulong(Mb) << uint(eb - em);
        ulong B2 = B * B;
        return (odd ? (B2 <= D) : (B2 < D)) ? 1u : 0u;
    }
    int k = em - eb;
    if (k >= 24) return 1u;
    ulong B2 = ulong(Mb) * ulong(Mb);
    uint sh = uint(48 - 2 * k);
    if ((D >> sh) != 0UL) return 1u;
    ulong Dsh = D << uint(2 * k);
    return (odd ? (B2 <= Dsh) : (B2 < Dsh)) ? 1u : 0u;
}

static inline uint hypotf_lt_asif_lane(float x, float y, constant HypotParams &p) {
    float ax = fabs(x);
    float ay = fabs(y);
    bool inbox = (ax < p.r) && (ay < p.r);
    float d = fma(y, y, fma(x, x, p.neg_cut));
    bool amb = inbox && (fabs(d) <= p.eps);
    uint res = (inbox && (d < 0.0f)) ? 1u : 0u;
    if (simd_any(amb)) {
        if (amb) res = exact_hypotf_lt_u64(x, y, p.r_bits);
    }
    return res;
}

static inline uint hypotf_lt_scaled_lane(float x, float y, float r) {
    float ax = fabs(x), ay = fabs(y);
    float a = max(ax, ay), b = min(ax, ay);
    float h;
    if (isinf(ax) || isinf(ay)) h = INFINITY;
    else if (isnan(ax) || isnan(ay)) h = NAN;
    else if (a == 0.0f) h = 0.0f;
    else {
        float q = b / a;
        h = a * sqrt(fma(q, q, 1.0f));
    }
    return (h < r) ? 1u : 0u;
}

kernel void hypot_lt_asif_kernel(
    device const float *xs [[buffer(0)]],
    device const float *ys [[buffer(1)]],
    device uint *out [[buffer(2)]],
    constant HypotParams &p [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    out[tid] = hypotf_lt_asif_lane(xs[tid], ys[tid], p);
}

kernel void hypot_lt_length_kernel(
    device const float *xs [[buffer(0)]],
    device const float *ys [[buffer(1)]],
    device uint *out [[buffer(2)]],
    constant HypotParams &p [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    out[tid] = (length(float2(xs[tid], ys[tid])) < p.r) ? 1u : 0u;
}

kernel void hypot_lt_scaled_kernel(
    device const float *xs [[buffer(0)]],
    device const float *ys [[buffer(1)]],
    device uint *out [[buffer(2)]],
    constant HypotParams &p [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    out[tid] = hypotf_lt_scaled_lane(xs[tid], ys[tid], p.r);
}

/* Compute-bound 64-neighbor pairwise radius-query kernels (zero FP64!). */
kernel void hypot_pair_asif_kernel(
    device const float *px [[buffer(0)]],
    device const float *py [[buffer(1)]],
    device uint *out [[buffer(2)]],
    constant HypotParams &p [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    float x0 = px[tid], y0 = py[tid];
    uint cnt = 0u;
    uint mask = p.n - 1u;
    for (uint j = 1u; j <= p.k_iters; j++) {
        uint idx = (tid + j) & mask;
        cnt += hypotf_lt_asif_lane(px[idx] - x0, py[idx] - y0, p);
    }
    out[tid] = cnt;
}

kernel void hypot_pair_length_kernel(
    device const float *px [[buffer(0)]],
    device const float *py [[buffer(1)]],
    device uint *out [[buffer(2)]],
    constant HypotParams &p [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    float x0 = px[tid], y0 = py[tid];
    uint cnt = 0u;
    uint mask = p.n - 1u;
    for (uint j = 1u; j <= p.k_iters; j++) {
        uint idx = (tid + j) & mask;
        cnt += (length(float2(px[idx] - x0, py[idx] - y0)) < p.r) ? 1u : 0u;
    }
    out[tid] = cnt;
}

kernel void hypot_pair_scaled_kernel(
    device const float *px [[buffer(0)]],
    device const float *py [[buffer(1)]],
    device uint *out [[buffer(2)]],
    constant HypotParams &p [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    float x0 = px[tid], y0 = py[tid];
    uint cnt = 0u;
    uint mask = p.n - 1u;
    for (uint j = 1u; j <= p.k_iters; j++) {
        uint idx = (tid + j) & mask;
        cnt += hypotf_lt_scaled_lane(px[idx] - x0, py[idx] - y0, p.r);
    }
    out[tid] = cnt;
}

/* Pure zero-FP64 exact u64 baseline (to measure fallback cost alone vs 2-FMA fast path). */
kernel void hypot_pair_u64_kernel(
    device const float *px [[buffer(0)]],
    device const float *py [[buffer(1)]],
    device uint *out [[buffer(2)]],
    constant HypotParams &p [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    float x0 = px[tid], y0 = py[tid];
    uint cnt = 0u;
    uint mask = p.n - 1u;
    for (uint j = 1u; j <= p.k_iters; j++) {
        uint idx = (tid + j) & mask;
        cnt += exact_hypotf_lt_u64(px[idx] - x0, py[idx] - y0, p.r_bits);
    }
    out[tid] = cnt;
}

/* --------------------------------------------------------------------------
 * Monotone exp/log preimage elimination vs Apple Metal hardware SFU
 * -------------------------------------------------------------------------- */
kernel void explog_asif_kernel(
    device const float *xs [[buffer(0)]],
    device uint *out [[buffer(1)]],
    constant ExpLogParams &p [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    float v = xs[tid];
    uint cnt = 0u;
    for (uint j = 0u; j < p.k_iters; j++) {
        uint a = (v > p.exp_k) ? 1u : 0u;
        uint b = (v > p.log_k) ? 1u : 0u;
        cnt += a + b;
        v = fma(v, 0.99609375f, 0.001953125f);
    }
    out[tid] = cnt;
}

kernel void explog_base_kernel(
    device const float *xs [[buffer(0)]],
    device uint *out [[buffer(1)]],
    constant ExpLogParams &p [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= p.n) return;
    float v = xs[tid];
    uint cnt = 0u;
    for (uint j = 0u; j < p.k_iters; j++) {
        uint a = (exp(v) > 0.5f) ? 1u : 0u;
        uint b = (log(v) > -1.0f) ? 1u : 0u;
        cnt += a + b;
        v = fma(v, 0.99609375f, 0.001953125f);
    }
    out[tid] = cnt;
}
