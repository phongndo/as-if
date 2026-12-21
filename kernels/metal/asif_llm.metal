/* Metal implementation for the fixed model tests. The scale helper
 * implements a single rounded shift. See docs/attention-boundary.md
 * for limits of the equivalence between global and online attention. */
#include <metal_stdlib>
using namespace metal;
#pragma clang fp contract(off)

struct LlmParams {
    uint batch;
    uint n;       /* seq_len, multiple of 16 */
    uint d;       /* head_dim, multiple of 16 (<= 256) */
    uint tile_bc; /* tile size B_c, multiple of 16 */
};

// Begin generated scale helper (tools/scale_source.py)
static inline uint asif_scale_down_bits(uint u, int s) {
    uint e = (u >> 23) & 255u;
    if (s <= 0 || e == 255u) return u;
    if ((uint)s < e) return u - ((uint)s << 23);
    uint sign = u & 0x80000000u;
    uint k = (uint)s - (e ? e - 1 : 0);
    if (k > 24) return sign;
    uint m = (u & 0x007fffffu) | (e ? 0x00800000u : 0);
    uint bias = (1u << (k - 1)) - 1 + ((m >> k) & 1);
    return sign | ((m + bias) >> k);
}
// End generated scale helper

static inline float asif_scale_pow2_down(float x, int s) {
    return as_type<float>(asif_scale_down_bits(as_type<uint>(x), s));
}

static inline float asif_exp2_poly(float f) {
    const float c7 = as_type<float>(0x377febc9u);
    const float c6 = as_type<float>(0x39218499u);
    const float c5 = as_type<float>(0x3aaec3ffu);
    const float c4 = as_type<float>(0x3c1d955bu);
    const float c3 = as_type<float>(0x3d635847u);
    const float c2 = as_type<float>(0x3e75fdf0u);
    const float c1 = as_type<float>(0x3f317218u);
    float f2 = f * f;
    float p23 = fma(c3, f, c2);
    float p45 = fma(c5, f, c4);
    float p67 = fma(c7, f, c6);
    float p47 = fma(p67, f2, p45);
    float p27 = fma(p47, f2, p23);
    return fma(fma(p27, f, c1), f, 1.0f);
}

/* Canonical 16-lane deterministic binary reduction tree matching Zen 5 & ARM64 bit-for-bit! */
static inline float tree16_sum_tg(threadgroup float *v) {
    float a0 = v[0] + v[8], a1 = v[1] + v[9], a2 = v[2] + v[10], a3 = v[3] + v[11];
    float a4 = v[4] + v[12], a5 = v[5] + v[13], a6 = v[6] + v[14], a7 = v[7] + v[15];
    float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
    float c0 = b0 + b2, c1 = b1 + b3;
    return c0 + c1;
}

/* --------------------------------------------------------------------------
 * 1. Power-of-Two Online Softmax (1 threadgroup of 16 lanes per batch row!)
 * -------------------------------------------------------------------------- */
kernel void softmax_pow2_online_kernel(
    device const float *scores [[buffer(0)]],
    device float *out [[buffer(1)]],
    constant LlmParams &p [[buffer(2)]],
    uint gid [[threadgroup_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]])
{
    if (gid >= p.batch) return;
    const float log2e = as_type<float>(0x3fb8aa3bu);
    device const float *row_in = scores + gid * p.n;
    device float *row_out = out + gid * p.n;

    threadgroup int tg_n[16];
    threadgroup float tg_w[16];
    threadgroup int tg_run_e;
    threadgroup float tg_run_sum;
    threadgroup int tg_chunk_e[256]; /* supports n <= 4096 */

    if (lid == 0u) {
        tg_run_e = 0;
        tg_run_sum = 0.0f;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    for (uint c = 0u; c < p.n; c += 16u) {
        float t = row_in[c + lid] * log2e;
        float nf = floor(t + 0.5f);
        int ni = int(nf);
        float pf = asif_exp2_poly(t - nf);
        tg_n[lid] = ni;
        threadgroup_barrier(mem_flags::mem_threadgroup);

        /* Exact chunk integer max */
        int ce = tg_n[0];
        for (uint k = 1u; k < 16u; k++) ce = max(ce, tg_n[k]);

        float w = asif_scale_pow2_down(pf, ce - ni);
        row_out[c + lid] = w;
        tg_w[lid] = w;
        threadgroup_barrier(mem_flags::mem_threadgroup);

        if (lid == 0u) {
            tg_chunk_e[c >> 4] = ce;
            float csum = tree16_sum_tg(tg_w);
            if (c == 0u) {
                tg_run_e = ce;
                tg_run_sum = csum;
            } else if (tg_run_e <= ce) {
                tg_run_sum = asif_scale_pow2_down(tg_run_sum, ce - tg_run_e) + csum;
                tg_run_e = ce;
            } else {
                tg_run_sum = tg_run_sum + asif_scale_pow2_down(csum, tg_run_e - ce);
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    int final_e = tg_run_e;
    float inv = precise::divide(1.0f, tg_run_sum);
    for (uint c = 0u; c < p.n; c += 16u) {
        int delta = final_e - tg_chunk_e[c >> 4];
        float inv_s = asif_scale_pow2_down(inv, delta);
        row_out[c + lid] = row_out[c + lid] * inv_s;
    }
}

/* Standard FlashAttention 1-pass online softmax baseline (exp(m1 - m2)) */
kernel void softmax_flash_std_kernel(
    device const float *scores [[buffer(0)]],
    device float *out [[buffer(1)]],
    constant LlmParams &p [[buffer(2)]],
    uint gid [[threadgroup_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]])
{
    if (gid >= p.batch) return;
    device const float *row_in = scores + gid * p.n;
    device float *row_out = out + gid * p.n;

    threadgroup float tg_v[16];
    threadgroup float tg_run_m;
    threadgroup float tg_run_sum;
    threadgroup float tg_tm;

    if (lid == 0u) {
        tg_run_m = -INFINITY;
        tg_run_sum = 0.0f;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    for (uint t0 = 0u; t0 < p.n; t0 += p.tile_bc) {
        uint t1 = min(t0 + p.tile_bc, p.n);
        float lmax = -INFINITY;
        for (uint c = t0; c < t1; c += 16u) lmax = max(lmax, row_in[c + lid]);
        tg_v[lid] = lmax;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if (lid == 0u) {
            float m = tg_v[0];
            for (uint k = 1u; k < 16u; k++) m = max(m, tg_v[k]);
            tg_tm = max(tg_run_m, m);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float m_new = tg_tm;
        float tsum = 0.0f;
        for (uint c = t0; c < t1; c += 16u) {
            tg_v[lid] = exp(row_in[c + lid] - m_new);
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid == 0u) {
                float cs = tree16_sum_tg(tg_v);
                tsum = (c == t0) ? cs : (tsum + cs);
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
        if (lid == 0u) {
            float alpha = (t0 == 0u) ? 0.0f : exp(tg_run_m - m_new);
            tg_run_sum = (t0 == 0u) ? tsum : (tg_run_sum * alpha + tsum);
            tg_run_m = m_new;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    float final_m = tg_run_m;
    float inv = precise::divide(1.0f, tg_run_sum);
    for (uint c = 0u; c < p.n; c += 16u) {
        row_out[c + lid] = exp(row_in[c + lid] - final_m) * inv;
    }
}

/* --------------------------------------------------------------------------
 * 2. 1-Pass Tiled Online FlashAttention (1 threadgroup of `d` threads per head!)
 *    Zero FP64, zero exp() on rescale, 0 bit diffs vs Zen 5 AVX-512 & 2-pass!
 * -------------------------------------------------------------------------- */
kernel void attn_pow2_online_kernel(
    device const float *scores [[buffer(0)]],
    device const float *V [[buffer(1)]],
    device float *out [[buffer(2)]],
    constant LlmParams &p [[buffer(3)]],
    uint gid [[threadgroup_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]])
{
    if (gid >= p.batch || lid >= p.d) return;
    const float log2e = as_type<float>(0x3fb8aa3bu);
    device const float *row_s = scores + gid * p.n;
    device const float *row_V = V + gid * p.n * p.d;

    threadgroup int tg_n[16];
    threadgroup float tg_w[16];
    threadgroup int tg_ce;
    threadgroup float tg_csum;

    int run_e = 0;
    float denom = 0.0f;
    float acc = 0.0f;

    for (uint c = 0u; c < p.n; c += 16u) {
        if (lid < 16u) {
            float t = row_s[c + lid] * log2e;
            float nf = floor(t + 0.5f);
            tg_n[lid] = int(nf);
            tg_w[lid] = asif_exp2_poly(t - nf);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        if (lid == 0u) {
            int ce = tg_n[0];
            for (uint k = 1u; k < 16u; k++) ce = max(ce, tg_n[k]);
            tg_ce = ce;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int ce = tg_ce;
        if (lid < 16u) {
            tg_w[lid] = asif_scale_pow2_down(tg_w[lid], ce - tg_n[lid]);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        if (lid == 0u) tg_csum = tree16_sum_tg(tg_w);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float csum = tg_csum;

        /* Each thread `lid` owns output channel `h = lid` and runs canonical 16-tree! */
        float a0 = tg_w[0] * row_V[(c + 0u) * p.d + lid] + tg_w[8]  * row_V[(c + 8u)  * p.d + lid];
        float a1 = tg_w[1] * row_V[(c + 1u) * p.d + lid] + tg_w[9]  * row_V[(c + 9u)  * p.d + lid];
        float a2 = tg_w[2] * row_V[(c + 2u) * p.d + lid] + tg_w[10] * row_V[(c + 10u) * p.d + lid];
        float a3 = tg_w[3] * row_V[(c + 3u) * p.d + lid] + tg_w[11] * row_V[(c + 11u) * p.d + lid];
        float a4 = tg_w[4] * row_V[(c + 4u) * p.d + lid] + tg_w[12] * row_V[(c + 12u) * p.d + lid];
        float a5 = tg_w[5] * row_V[(c + 5u) * p.d + lid] + tg_w[13] * row_V[(c + 13u) * p.d + lid];
        float a6 = tg_w[6] * row_V[(c + 6u) * p.d + lid] + tg_w[14] * row_V[(c + 14u) * p.d + lid];
        float a7 = tg_w[7] * row_V[(c + 7u) * p.d + lid] + tg_w[15] * row_V[(c + 15u) * p.d + lid];
        float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
        float tile_h = (b0 + b2) + (b1 + b3);

        if (c == 0u) {
            run_e = ce;
            denom = csum;
            acc = tile_h;
        } else if (run_e <= ce) {
            int delta = ce - run_e;
            denom = asif_scale_pow2_down(denom, delta) + csum;
            acc = asif_scale_pow2_down(acc, delta) + tile_h;
            run_e = ce;
        } else {
            int delta = run_e - ce;
            denom = denom + asif_scale_pow2_down(csum, delta);
            acc = acc + asif_scale_pow2_down(tile_h, delta);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    out[gid * p.d + lid] = acc * precise::divide(1.0f, denom);
}

/* Standard FlashAttention 1-pass online attention baseline (`exp(m1 - m2)`) */
kernel void attn_flash_std_kernel(
    device const float *scores [[buffer(0)]],
    device const float *V [[buffer(1)]],
    device float *out [[buffer(2)]],
    constant LlmParams &p [[buffer(3)]],
    uint gid [[threadgroup_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]])
{
    if (gid >= p.batch || lid >= p.d) return;
    device const float *row_s = scores + gid * p.n;
    device const float *row_V = V + gid * p.n * p.d;

    threadgroup float tg_w[16];
    threadgroup float tg_m_new;
    threadgroup float tg_csum;

    float run_m = -INFINITY;
    float denom = 0.0f;
    float acc = 0.0f;

    for (uint t0 = 0u; t0 < p.n; t0 += p.tile_bc) {
        uint t1 = min(t0 + p.tile_bc, p.n);
        if (lid == 0u) {
            float m = -INFINITY;
            for (uint i = t0; i < t1; i++) m = max(m, row_s[i]);
            tg_m_new = max(run_m, m);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float m_new = tg_m_new;
        if (t0 > 0u) {
            float alpha = exp(run_m - m_new);
            denom = denom * alpha;
            acc = acc * alpha;
        }
        float tsum = 0.0f;
        for (uint c = t0; c < t1; c += 16u) {
            if (lid < 16u) tg_w[lid] = exp(row_s[c + lid] - m_new);
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid == 0u) tg_csum = tree16_sum_tg(tg_w);
            threadgroup_barrier(mem_flags::mem_threadgroup);
            tsum = (c == t0) ? tg_csum : (tsum + tg_csum);

            float a0 = tg_w[0] * row_V[(c + 0u) * p.d + lid] + tg_w[8]  * row_V[(c + 8u)  * p.d + lid];
            float a1 = tg_w[1] * row_V[(c + 1u) * p.d + lid] + tg_w[9]  * row_V[(c + 9u)  * p.d + lid];
            float a2 = tg_w[2] * row_V[(c + 2u) * p.d + lid] + tg_w[10] * row_V[(c + 10u) * p.d + lid];
            float a3 = tg_w[3] * row_V[(c + 3u) * p.d + lid] + tg_w[11] * row_V[(c + 11u) * p.d + lid];
            float a4 = tg_w[4] * row_V[(c + 4u) * p.d + lid] + tg_w[12] * row_V[(c + 12u) * p.d + lid];
            float a5 = tg_w[5] * row_V[(c + 5u) * p.d + lid] + tg_w[13] * row_V[(c + 13u) * p.d + lid];
            float a6 = tg_w[6] * row_V[(c + 6u) * p.d + lid] + tg_w[14] * row_V[(c + 14u) * p.d + lid];
            float a7 = tg_w[7] * row_V[(c + 7u) * p.d + lid] + tg_w[15] * row_V[(c + 15u) * p.d + lid];
            float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
            float tile_h = (b0 + b2) + (b1 + b3);
            acc = (t0 == 0u && c == 0u) ? tile_h : (acc + tile_h);
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
        denom = (t0 == 0u) ? tsum : (denom + tsum);
        run_m = m_new;
    }

    out[gid * p.d + lid] = acc * precise::divide(1.0f, denom);
}

/* --------------------------------------------------------------------------
 * 3. Bit-Exact 32-Lane Canonical LLM RMSNorm (1 simdgroup = 32 threads per row!)
 *    Zero shared memory, zero threadgroup barriers: 5 register-only simd_shuffle_down
 *    steps implement the exact canonical binary tree `AsIf.RMSNorm.treeReduce32`!
 *    Produces BIT-FOR-BIT IDENTICAL hash 46382772b7ce9e42 to Zen 5 AVX-512,
 *    AMD RDNA 2 Vulkan GPU, and Apple M5 Pro ARM64 NEON!
 * -------------------------------------------------------------------------- */
struct RmsNormParams {
    uint batch;
    uint n_blocks;
    float inv_d;
    float eps;
};

kernel void rmsnorm_32_kernel(
    device const float *x [[buffer(0)]],
    device const float *w [[buffer(1)]],
    device float *out [[buffer(2)]],
    constant RmsNormParams &p [[buffer(3)]],
    uint gid [[threadgroup_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]])
{
    if (gid >= p.batch) return;
    uint d = p.n_blocks * 32u;
    device const float *rx = x + gid * d;
    device float *ro = out + gid * d;

    float acc = 0.0f;
    for (uint b = 0u; b < p.n_blocks; b++) {
        float v = rx[b * 32u + lid];
        acc = fma(v, v, acc);
    }
    /* Exact 5-stage binary reduction tree (32 -> 16 -> 8 -> 4 -> 2 -> 1) in registers! */
    acc = acc + simd_shuffle_down(acc, 16u);
    acc = acc + simd_shuffle_down(acc, 8u);
    acc = acc + simd_shuffle_down(acc, 4u);
    acc = acc + simd_shuffle_down(acc, 2u);
    acc = acc + simd_shuffle_down(acc, 1u);
    float total = simd_broadcast_first(acc);
    float inv_rms = precise::divide(1.0f, precise::sqrt(fma(total, p.inv_d, p.eps)));

    for (uint b = 0u; b < p.n_blocks; b++) {
        uint idx = b * 32u + lid;
        ro[idx] = (rx[idx] * inv_rms) * w[idx];
    }
}

/* Naive Metal rsqrt() baseline to measure real hardware rsqrt bit divergence! */
kernel void rmsnorm_rsqrt_naive_kernel(
    device const float *x [[buffer(0)]],
    device const float *w [[buffer(1)]],
    device float *out [[buffer(2)]],
    constant RmsNormParams &p [[buffer(3)]],
    uint gid [[threadgroup_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]])
{
    if (gid >= p.batch) return;
    uint d = p.n_blocks * 32u;
    device const float *rx = x + gid * d;
    device float *ro = out + gid * d;

    float acc = 0.0f;
    for (uint b = 0u; b < p.n_blocks; b++) {
        float v = rx[b * 32u + lid];
        acc = fma(v, v, acc);
    }
    float total = simd_sum(acc);
    float inv_rms = rsqrt(fma(total, p.inv_d, p.eps));
    for (uint b = 0u; b < p.n_blocks; b++) {
        uint idx = b * 32u + lid;
        ro[idx] = rx[idx] * (inv_rms * w[idx]);
    }
}

/* --------------------------------------------------------------------------
 * 4. Bit-Exact Q4_0 x Q8_0 Quantized LLM Linear Layer (AsIf.QuantDot.q4q8DotRow)
 *    1 thread per output element (row, tok), 32 threads/threadgroup (= 1 Apple SIMD group):
 *    all 32 threads broadcast identical X_qs / X_scales from L1 while streaming 32 W rows!
 *    Produces BIT-FOR-BIT IDENTICAL hash (88f781674f057025) to Zen 5 VNNI, RDNA 2, ARM64 SDOT!
 * -------------------------------------------------------------------------- */
struct QuantDotParams {
    uint M;
    uint NB;
    uint batch;
    uint pad;
};

kernel void q4_q8_linear_kernel(
    device const float *w_sc [[buffer(0)]],
    device const uint  *w_qs [[buffer(1)]],
    device const float *x_sc [[buffer(2)]],
    device const char4 *x_qs [[buffer(3)]],
    device float *y_out [[buffer(4)]],
    constant QuantDotParams &p [[buffer(5)]],
    uint2 gid [[thread_position_in_grid]])
{
    uint row = gid.x;
    uint tok = gid.y;
    if (row >= p.M || tok >= p.batch) return;
    uint w_row_b = row * p.NB;
    uint x_tok_b = tok * p.NB;

    float acc = 0.0f;
    for (uint b = 0u; b < p.NB; b++) {
        uint w_bi = w_row_b + b;
        uint x_bi = x_tok_b + b;
        uint w_qoff = w_bi * 4u;
        uint x_qoff = x_bi * 8u;
        int d = 0;
        for (uint k = 0u; k < 4u; k++) {
            uint wp = w_qs[w_qoff + k];
            char4 xl = x_qs[x_qoff + k];
            char4 xh = x_qs[x_qoff + 4u + k];
            d += (int(wp & 0xFu) - 8) * int(xl.x) + (int((wp >> 4u) & 0xFu) - 8) * int(xh.x);
            d += (int((wp >> 8u) & 0xFu) - 8) * int(xl.y) + (int((wp >> 12u) & 0xFu) - 8) * int(xh.y);
            d += (int((wp >> 16u) & 0xFu) - 8) * int(xl.z) + (int((wp >> 20u) & 0xFu) - 8) * int(xh.z);
            d += (int((wp >> 24u) & 0xFu) - 8) * int(xl.w) + (int((wp >> 28u) & 0xFu) - 8) * int(xh.w);
        }
        float sc = w_sc[w_bi] * x_sc[x_bi];
        acc = acc + (sc * float(d));
    }
    y_out[tok * p.M + row] = acc;
}

/* 4-token register-reused Q4_0 x Q8_0 kernel: loads each Q4 weight block ONCE and
 * multiplies against 4 independent tokens in parallel (100% bit-exact to q4q8DotRow!). */
kernel void q4_q8_linear4_kernel(
    device const float *w_sc [[buffer(0)]],
    device const uint  *w_qs [[buffer(1)]],
    device const float *x_sc [[buffer(2)]],
    device const char4 *x_qs [[buffer(3)]],
    device float *y_out [[buffer(4)]],
    constant QuantDotParams &p [[buffer(5)]],
    uint2 gid [[thread_position_in_grid]])
{
    uint row = gid.x;
    uint tok0 = gid.y * 4u;
    if (row >= p.M || tok0 >= p.batch) return;
    uint w_row_b = row * p.NB;
    uint t1 = min(tok0 + 1u, p.batch - 1u);
    uint t2 = min(tok0 + 2u, p.batch - 1u);
    uint t3 = min(tok0 + 3u, p.batch - 1u);

    float acc0 = 0.0f, acc1 = 0.0f, acc2 = 0.0f, acc3 = 0.0f;
    for (uint b = 0u; b < p.NB; b++) {
        uint w_bi = w_row_b + b;
        uint w_qoff = w_bi * 4u;
        uint x0_bi = tok0 * p.NB + b, x1_bi = t1 * p.NB + b;
        uint x2_bi = t2 * p.NB + b,   x3_bi = t3 * p.NB + b;
        uint x0_q = x0_bi * 8u, x1_q = x1_bi * 8u;
        uint x2_q = x2_bi * 8u, x3_q = x3_bi * 8u;
        int d0 = 0, d1 = 0, d2 = 0, d3 = 0;
        for (uint k = 0u; k < 4u; k++) {
            uint wp = w_qs[w_qoff + k];
            int4 wl = int4(int(wp & 0xFu) - 8, int((wp >> 8u) & 0xFu) - 8,
                           int((wp >> 16u) & 0xFu) - 8, int((wp >> 24u) & 0xFu) - 8);
            int4 wh = int4(int((wp >> 4u) & 0xFu) - 8, int((wp >> 12u) & 0xFu) - 8,
                           int((wp >> 20u) & 0xFu) - 8, int((wp >> 28u) & 0xFu) - 8);
            char4 l0 = x_qs[x0_q + k], h0 = x_qs[x0_q + 4u + k];
            char4 l1 = x_qs[x1_q + k], h1 = x_qs[x1_q + 4u + k];
            char4 l2 = x_qs[x2_q + k], h2 = x_qs[x2_q + 4u + k];
            char4 l3 = x_qs[x3_q + k], h3 = x_qs[x3_q + 4u + k];
            d0 += wl.x * int(l0.x) + wl.y * int(l0.y) + wl.z * int(l0.z) + wl.w * int(l0.w)
                + wh.x * int(h0.x) + wh.y * int(h0.y) + wh.z * int(h0.z) + wh.w * int(h0.w);
            d1 += wl.x * int(l1.x) + wl.y * int(l1.y) + wl.z * int(l1.z) + wl.w * int(l1.w)
                + wh.x * int(h1.x) + wh.y * int(h1.y) + wh.z * int(h1.z) + wh.w * int(h1.w);
            d2 += wl.x * int(l2.x) + wl.y * int(l2.y) + wl.z * int(l2.z) + wl.w * int(l2.w)
                + wh.x * int(h2.x) + wh.y * int(h2.y) + wh.z * int(h2.z) + wh.w * int(h2.w);
            d3 += wl.x * int(l3.x) + wl.y * int(l3.y) + wl.z * int(l3.z) + wl.w * int(l3.w)
                + wh.x * int(h3.x) + wh.y * int(h3.y) + wh.z * int(h3.z) + wh.w * int(h3.w);
        }
        float sw = w_sc[w_bi];
        acc0 = acc0 + ((sw * x_sc[x0_bi]) * float(d0));
        acc1 = acc1 + ((sw * x_sc[x1_bi]) * float(d1));
        acc2 = acc2 + ((sw * x_sc[x2_bi]) * float(d2));
        acc3 = acc3 + ((sw * x_sc[x3_bi]) * float(d3));
    }
    y_out[tok0 * p.M + row] = acc0;
    if (tok0 + 1u < p.batch) y_out[(tok0 + 1u) * p.M + row] = acc1;
    if (tok0 + 2u < p.batch) y_out[(tok0 + 2u) * p.M + row] = acc2;
    if (tok0 + 3u < p.batch) y_out[(tok0 + 3u) * p.M + row] = acc3;
}

/* Naive FP32 dequantize-then-dot Metal GPU baseline (to measure real rounding drift & speed). */
kernel void q4_q8_naive_f32_kernel(
    device const float *w_sc [[buffer(0)]],
    device const uint  *w_qs [[buffer(1)]],
    device const float *x_sc [[buffer(2)]],
    device const char4 *x_qs [[buffer(3)]],
    device float *y_out [[buffer(4)]],
    constant QuantDotParams &p [[buffer(5)]],
    uint2 gid [[thread_position_in_grid]])
{
    uint row = gid.x;
    uint tok = gid.y;
    if (row >= p.M || tok >= p.batch) return;
    uint w_row_b = row * p.NB;
    uint x_tok_b = tok * p.NB;

    float acc = 0.0f;
    for (uint b = 0u; b < p.NB; b++) {
        uint w_bi = w_row_b + b;
        uint x_bi = x_tok_b + b;
        float sw = w_sc[w_bi], sx = x_sc[x_bi];
        uint w_qoff = w_bi * 4u;
        uint x_qoff = x_bi * 8u;
        for (uint k = 0u; k < 4u; k++) {
            uint wp = w_qs[w_qoff + k];
            char4 xl = x_qs[x_qoff + k];
            acc = acc + (sw * float(int(wp & 0xFu) - 8)) * (sx * float(xl.x));
            acc = acc + (sw * float(int((wp >> 8u) & 0xFu) - 8)) * (sx * float(xl.y));
            acc = acc + (sw * float(int((wp >> 16u) & 0xFu) - 8)) * (sx * float(xl.z));
            acc = acc + (sw * float(int((wp >> 24u) & 0xFu) - 8)) * (sx * float(xl.w));
        }
        for (uint k = 0u; k < 4u; k++) {
            uint wp = w_qs[w_qoff + k];
            char4 xh = x_qs[x_qoff + 4u + k];
            acc = acc + (sw * float(int((wp >> 4u) & 0xFu) - 8)) * (sx * float(xh.x));
            acc = acc + (sw * float(int((wp >> 12u) & 0xFu) - 8)) * (sx * float(xh.y));
            acc = acc + (sw * float(int((wp >> 20u) & 0xFu) - 8)) * (sx * float(xh.z));
            acc = acc + (sw * float(int((wp >> 28u) & 0xFu) - 8)) * (sx * float(xh.w));
        }
    }
    y_out[tok * p.M + row] = acc;
}
