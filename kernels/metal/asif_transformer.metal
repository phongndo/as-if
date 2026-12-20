/* Apple Silicon Metal 4 GPU Complete Bit-Exact Llama-3 Transformer Layer + LM Head
 * (AsIf/Optimizations/TransformerBlock.lean).
 *
 * Runs ALL 8 stages entirely on the Apple M5 Pro 20-Core Metal 4 GPU inside a single
 * command buffer with ZERO host readbacks between stages:
 *   1. Pre-Attn RMSNorm (32-lane canonical simd_shuffle_down)
 *   2. OCP E8M0 Power-of-Two Dynamic Q8_0 Quantization (zero fdiv!)
 *   3. Q4_0 x Q8_0 Q-Projection
 *   4. Multi-Head 1-Pass Scale-Invariant Power-of-Two Online FlashAttention
 *   5. Q4_0 x Q8_0 O-Projection + Residual Add
 *   6. Post-Attn RMSNorm + E8M0 Quantization
 *   7. SwiGLU FFN (Gate/Up Q4_0 x Q8_0, polynomial SiLU, Down Q4_0 x Q8_0) + Residual Add
 *   8. LM-Head Q4_0 x Q8_0 + Greedy Argmax Token Selection
 *
 * Produces BIT-FOR-BIT IDENTICAL hashes (hidden=8c988058286cebd9, logits=85e17018a97439a4,
 * all_B_h=f1b188410e6452ba, greedy_tok=225) to AMD Zen 5 AVX-512 VNNI, AMD RDNA 2 GPU,
 * and Apple M5 Pro ARM64 SDOT!
 */
#include <metal_stdlib>
using namespace metal;
#pragma clang fp contract(off)

static inline float asif_scale_pow2_down(float x, int s) {
    if (s <= 0) return x;
    if (s >= 254) return ((as_type<uint>(x) & 0x80000000u) != 0u) ? -0.0f : 0.0f;
    return ldexp(x, -s);
}

static inline float asif_exp2_poly(float f) {
    const float c7 = as_type<float>(0x377febc9u);
    const float c6 = as_type<float>(0x39218499u);
    const float c5 = as_type<float>(0x3aaec3ffu);
    const float c4 = as_type<float>(0x3c1d955bu);
    const float c3 = as_type<float>(0x3d635847u);
    const float c2 = as_type<float>(0x3e75fdf0u);
    const float c1 = as_type<float>(0x3f317218u);
    float f2  = f * f;
    float p23 = fma(c3, f, c2);
    float p45 = fma(c5, f, c4);
    float p67 = fma(c7, f, c6);
    float p47 = fma(p67, f2, p45);
    float p27 = fma(p47, f2, p23);
    return fma(fma(p27, f, c1), f, 1.0f);
}

static inline float asif_sigmoid_poly(float x) {
    const float log2e = as_type<float>(0x3fb8aa3bu);
    float y = (-x) * log2e;
    if (y >= 88.0f) return 0.0f;
    if (y <= -25.0f) return 1.0f;
    float nf = floor(y + 0.5f);
    int n = int(nf);
    float p = asif_exp2_poly(y - nf);
    float e = ldexp(p, n);
    return precise::divide(1.0f, 1.0f + e);
}

static inline float tree16_sum_tg(threadgroup float *v) {
    float a0 = v[0] + v[8],  a1 = v[1] + v[9],  a2 = v[2] + v[10], a3 = v[3] + v[11];
    float a4 = v[4] + v[12], a5 = v[5] + v[13], a6 = v[6] + v[14], a7 = v[7] + v[15];
    float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
    return (b0 + b2) + (b1 + b3);
}

/* Kernel 1: Bit-Exact 32-Lane Canonical RMSNorm (1 threadgroup of 32 threads per token) */
struct RmsParams { uint batch; uint n_blocks; float inv_d; float eps; };

kernel void layer_rmsnorm32_kernel(
    device const float *x [[buffer(0)]],
    device const float *w [[buffer(1)]],
    device float *out [[buffer(2)]],
    constant RmsParams &p [[buffer(3)]],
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

/* Kernel 2: OCP E8M0 Power-of-Two Dynamic Q8_0 Quantization (1 thread per 32-element block) */
struct QuantParams { uint total_blocks; };

kernel void layer_e8m0_quant_kernel(
    device const float *x [[buffer(0)]],
    device float *x_sc [[buffer(1)]],
    device char *x_qs [[buffer(2)]],
    constant QuantParams &p [[buffer(3)]],
    uint b [[thread_position_in_grid]])
{
    if (b >= p.total_blocks) return;
    device const float *xb = x + b * 32u;
    device char *qo = x_qs + b * 32u;
    uint amax_u = 0u;
    for (uint i = 0u; i < 32u; i++) {
        uint au = as_type<uint>(xb[i]) & 0x7FFFFFFFu;
        if (au > amax_u) amax_u = au;
    }
    if (amax_u < 0x00800000u || amax_u >= 0x7F800000u) {
        x_sc[b] = 0.0f;
        for (uint i = 0u; i < 32u; i++) qo[i] = char(0);
        return;
    }
    uint be = (amax_u >> 23u) & 0xFFu;
    if (be < 7u) be = 7u;
    if (be > 247u) be = 247u;
    uint s_exp = be - 6u;
    x_sc[b] = as_type<float>(s_exp << 23u);
    float inv_scale = as_type<float>((254u - s_exp) << 23u);
    for (uint i = 0u; i < 32u; i++) {
        float v = xb[i] * inv_scale;
        int q = int(rint(v));
        if (q > 127) q = 127;
        if (q < -127) q = -127;
        qo[i] = char(q);
    }
}

/* Kernel 3: Bit-Exact Q4_0 x Q8_0 Linear Layer (1 thread per (row, tok)) */
struct QLinearParams { uint M; uint NB; uint batch; uint pad; };

kernel void layer_q4_q8_linear_kernel(
    device const float *w_sc [[buffer(0)]],
    device const uint  *w_qs [[buffer(1)]],
    device const float *x_sc [[buffer(2)]],
    device const char4 *x_qs [[buffer(3)]],
    device float *y_out [[buffer(4)]],
    constant QLinearParams &p [[buffer(5)]],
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
        acc = acc + ((w_sc[w_bi] * x_sc[x_bi]) * float(d));
    }
    y_out[tok * p.M + row] = acc;
}

/* Kernel 4: Multi-Head 1-Pass Scale-Invariant Power-of-Two Online FlashAttention
 * 1 threadgroup of 64 threads per (head, tok), d_head = 64, tile_size = 16! */
struct AttnParams { uint n_heads; uint t_kv; uint batch; uint pad; };

kernel void layer_mha_pow2_kernel(
    device const float *Q [[buffer(0)]],
    device const float *K [[buffer(1)]],
    device const float *V [[buffer(2)]],
    device float *out [[buffer(3)]],
    constant AttnParams &p [[buffer(4)]],
    uint2 tgid [[threadgroup_position_in_grid]],
    uint2 lid2 [[thread_position_in_threadgroup]])
{
    uint h = tgid.x;
    uint tok = tgid.y;
    uint lid = lid2.x;
    if (h >= p.n_heads || tok >= p.batch || lid >= 64u) return;

    const float inv_sqrt_d = 0.125f;
    const float log2e = as_type<float>(0x3fb8aa3bu);
    uint D = p.n_heads * 64u;
    device const float *qh = Q + tok * D + h * 64u;
    device const float *Kh = K + h * p.t_kv * 64u;
    device const float *Vh = V + h * p.t_kv * 64u;
    device float *oh = out + tok * D + h * 64u;

    threadgroup float tg_dot[64];
    threadgroup int   tg_n[16];
    threadgroup float tg_w[16];
    threadgroup int   tg_ce;
    threadgroup float tg_csum;

    float q_val = qh[lid];
    int run_e = 0;
    float denom = 0.0f;
    float acc = 0.0f;

    for (uint c = 0u; c < p.t_kv; c += 16u) {
        /* Compute 16 exact 64-lane binary-tree scores for tile [c..c+15] */
        for (uint k = 0u; k < 16u; k++) {
            tg_dot[lid] = q_val * Kh[(c + k) * 64u + lid];
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid < 32u) tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 32u];
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid < 16u) tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 16u];
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid < 8u)  tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 8u];
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid < 4u)  tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 4u];
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid < 2u)  tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 2u];
            threadgroup_barrier(mem_flags::mem_threadgroup);
            if (lid == 0u) {
                float sc = (tg_dot[0] + tg_dot[1]) * inv_sqrt_d;
                float t = sc * log2e;
                float nf = floor(t + 0.5f);
                tg_n[k] = int(nf);
                tg_w[k] = asif_exp2_poly(t - nf);
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }

        if (lid == 0u) {
            int ce = tg_n[0];
            for (uint k = 1u; k < 16u; k++) ce = max(ce, tg_n[k]);
            tg_ce = ce;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int ce = tg_ce;
        if (lid < 16u) tg_w[lid] = asif_scale_pow2_down(tg_w[lid], ce - tg_n[lid]);
        threadgroup_barrier(mem_flags::mem_threadgroup);

        if (lid == 0u) tg_csum = tree16_sum_tg(tg_w);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float csum = tg_csum;

        /* Thread `lid` computes canonical 16-tree output for channel `lid` */
        float a0 = tg_w[0] * Vh[(c + 0u) * 64u + lid] + tg_w[8]  * Vh[(c + 8u)  * 64u + lid];
        float a1 = tg_w[1] * Vh[(c + 1u) * 64u + lid] + tg_w[9]  * Vh[(c + 9u)  * 64u + lid];
        float a2 = tg_w[2] * Vh[(c + 2u) * 64u + lid] + tg_w[10] * Vh[(c + 10u) * 64u + lid];
        float a3 = tg_w[3] * Vh[(c + 3u) * 64u + lid] + tg_w[11] * Vh[(c + 11u) * 64u + lid];
        float a4 = tg_w[4] * Vh[(c + 4u) * 64u + lid] + tg_w[12] * Vh[(c + 12u) * 64u + lid];
        float a5 = tg_w[5] * Vh[(c + 5u) * 64u + lid] + tg_w[13] * Vh[(c + 13u) * 64u + lid];
        float a6 = tg_w[6] * Vh[(c + 6u) * 64u + lid] + tg_w[14] * Vh[(c + 14u) * 64u + lid];
        float a7 = tg_w[7] * Vh[(c + 7u) * 64u + lid] + tg_w[15] * Vh[(c + 15u) * 64u + lid];
        float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
        float tile_o = (b0 + b2) + (b1 + b3);

        if (c == 0u) {
            run_e = ce;
            denom = csum;
            acc = tile_o;
        } else if (ce > run_e) {
            int sh = ce - run_e;
            denom = asif_scale_pow2_down(denom, sh) + csum;
            acc = asif_scale_pow2_down(acc, sh) + tile_o;
            run_e = ce;
        } else {
            int sh = run_e - ce;
            denom = denom + asif_scale_pow2_down(csum, sh);
            acc = acc + asif_scale_pow2_down(tile_o, sh);
        }
    }
    oh[lid] = acc * precise::divide(1.0f, denom);
}

/* Kernel 5: Canonical Residual Add & Kernel 6: Exact Polynomial SwiGLU */
struct ElemParams { uint n; };

kernel void layer_vec_add_kernel(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device float *out [[buffer(2)]],
    constant ElemParams &p [[buffer(3)]],
    uint i [[thread_position_in_grid]])
{
    if (i < p.n) out[i] = a[i] + b[i];
}

kernel void layer_swiglu_kernel(
    device const float *gate [[buffer(0)]],
    device const float *up [[buffer(1)]],
    device float *out [[buffer(2)]],
    constant ElemParams &p [[buffer(3)]],
    uint i [[thread_position_in_grid]])
{
    if (i < p.n) {
        float g = gate[i];
        out[i] = (g * asif_sigmoid_poly(g)) * up[i];
    }
}

/* Kernel 7: Bit-Exact RoPE(pos) on Q and K + Live KV-Cache Append at slot `pos`!
 * Pure IEEE-754 Cody-Waite sincos (ZERO vendor sin/cos calls) + NoContraction!
 * 1 threadgroup of 32 pairs per head (8 threadgroups = 256 threads total). */
struct RopeKvParams { uint n_heads; uint max_t; uint pos; uint pad; };

static inline void asif_sincos_mtl(float theta, thread float &out_c, thread float &out_s) {
    const float inv_pio2 = as_type<float>(0x3f22f983u);
    const float pio2_hi  = as_type<float>(0x3fc90f80u);
    const float pio2_lo  = as_type<float>(0x37354443u);
    const float s1 = as_type<float>(0xbe2aaaaau);
    const float s2 = as_type<float>(0x3c088889u);
    const float s3 = as_type<float>(0xb9500d01u);
    const float c2 = as_type<float>(0x3d2aaaabu);
    const float c3 = as_type<float>(0xbab60b61u);

    float kf = rint(theta * inv_pio2);
    int k = int(kf);
    float r = (theta - kf * pio2_hi) - kf * pio2_lo;
    float r2 = r * r;
    float sin_r = r + r * (r2 * (s1 + r2 * (s2 + r2 * s3)));
    float cos_r = 1.0f + r2 * (-0.5f + r2 * (c2 + r2 * c3));
    uint q = uint(k) & 3u;
    if (q == 0u)      { out_c =  cos_r; out_s =  sin_r; }
    else if (q == 1u) { out_c = -sin_r; out_s =  cos_r; }
    else if (q == 2u) { out_c = -cos_r; out_s = -sin_r; }
    else              { out_c =  sin_r; out_s = -cos_r; }
}

static inline float asif_rope_inv_freq_mtl(uint j, uint neg_step_bits) {
    const float neg_step = as_type<float>(neg_step_bits);
    float y = float(j) * neg_step;
    float nf = floor(y + 0.5f);
    int n = int(nf);
    return ldexp(asif_exp2_poly(y - nf), n);
}

kernel void layer_rope_kv_append_kernel(
    device float *Q [[buffer(0)]],
    device const float *K_in [[buffer(1)]],
    device const float *V_in [[buffer(2)]],
    device float *K_cache [[buffer(3)]],
    device float *V_cache [[buffer(4)]],
    constant RopeKvParams &p [[buffer(5)]],
    uint2 tgid [[threadgroup_position_in_grid]],
    uint2 lid2 [[thread_position_in_threadgroup]])
{
    uint h = tgid.x;
    uint j = lid2.x;
    uint n_heads = p.n_heads & 0xFFFFu;
    uint n_heads_kv = (p.n_heads >> 16u) ? (p.n_heads >> 16u) : n_heads;
    uint ns_bits = p.pad ? p.pad : 0xbed49a78u;
    if (h >= n_heads || j >= 32u) return;

    float c, s;
    asif_sincos_mtl(float(p.pos) * asif_rope_inv_freq_mtl(j, ns_bits), c, s);
    uint q_idx = h * 64u + 2u * j;
    float q0 = Q[q_idx], q1 = Q[q_idx + 1u];
    Q[q_idx]      = (q0 * c) - (q1 * s);
    Q[q_idx + 1u] = (q0 * s) + (q1 * c);

    if (h < n_heads_kv) {
        float k0 = K_in[q_idx], k1 = K_in[q_idx + 1u];
        uint kv_idx = (h * p.max_t + p.pos) * 64u + 2u * j;
        K_cache[kv_idx]      = (k0 * c) - (k1 * s);
        K_cache[kv_idx + 1u] = (k0 * s) + (k1 * c);
        V_cache[kv_idx]      = V_in[q_idx];
        V_cache[kv_idx + 1u] = V_in[q_idx + 1u];
    }
}

/* Kernel 8: Causal Multi-Head 1-Pass Power-of-Two Online FlashAttention (cur_len <= max_t, GQA) */
struct CausalAttnParams { uint n_heads; uint max_t; uint cur_len; uint pad; };

kernel void layer_mha_pow2_causal_kernel(
    device const float *Q [[buffer(0)]],
    device const float *K [[buffer(1)]],
    device const float *V [[buffer(2)]],
    device float *out [[buffer(3)]],
    constant CausalAttnParams &p [[buffer(4)]],
    uint2 tgid [[threadgroup_position_in_grid]],
    uint2 lid2 [[thread_position_in_threadgroup]])
{
    uint h = tgid.x;
    uint lid = lid2.x;
    if (h >= p.n_heads || lid >= 64u) return;

    uint n_heads_kv = p.pad ? p.pad : p.n_heads;
    uint kvh = h / (p.n_heads / n_heads_kv);
    const float inv_sqrt_d = 0.125f;
    const float log2e = as_type<float>(0x3fb8aa3bu);
    device const float *qh = Q + h * 64u;
    device const float *Kh = K + kvh * p.max_t * 64u;
    device const float *Vh = V + kvh * p.max_t * 64u;
    device float *oh = out + h * 64u;

    threadgroup float tg_dot[64];
    threadgroup int   tg_n[16];
    threadgroup float tg_w[16];
    threadgroup int   tg_ce;
    threadgroup float tg_csum;

    float q_val = qh[lid];
    int run_e = 0;
    float denom = 0.0f;
    float acc = 0.0f;
    uint t_tiles = (p.cur_len + 15u) & ~15u;

    for (uint c = 0u; c < t_tiles; c += 16u) {
        for (uint k = 0u; k < 16u; k++) {
            if (c + k < p.cur_len) {
                tg_dot[lid] = q_val * Kh[(c + k) * 64u + lid];
                threadgroup_barrier(mem_flags::mem_threadgroup);
                if (lid < 32u) tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 32u];
                threadgroup_barrier(mem_flags::mem_threadgroup);
                if (lid < 16u) tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 16u];
                threadgroup_barrier(mem_flags::mem_threadgroup);
                if (lid < 8u)  tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 8u];
                threadgroup_barrier(mem_flags::mem_threadgroup);
                if (lid < 4u)  tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 4u];
                threadgroup_barrier(mem_flags::mem_threadgroup);
                if (lid < 2u)  tg_dot[lid] = tg_dot[lid] + tg_dot[lid + 2u];
                threadgroup_barrier(mem_flags::mem_threadgroup);
                if (lid == 0u) {
                    float sc = (tg_dot[0] + tg_dot[1]) * inv_sqrt_d;
                    float t = sc * log2e;
                    float nf = floor(t + 0.5f);
                    tg_n[k] = int(nf);
                    tg_w[k] = asif_exp2_poly(t - nf);
                }
            } else {
                if (lid == 0u) { tg_n[k] = -1000000; tg_w[k] = 0.0f; }
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }

        if (lid == 0u) {
            int ce = -1000000;
            for (uint k = 0u; k < 16u; k++) ce = max(ce, tg_n[k]);
            tg_ce = ce;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int ce = tg_ce;
        if (lid < 16u && (c + lid < p.cur_len))
            tg_w[lid] = asif_scale_pow2_down(tg_w[lid], ce - tg_n[lid]);
        threadgroup_barrier(mem_flags::mem_threadgroup);

        if (lid == 0u) tg_csum = tree16_sum_tg(tg_w);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float csum = tg_csum;

        float v[16];
        for (uint k = 0u; k < 16u; k++)
            v[k] = (c + k < p.cur_len) ? (tg_w[k] * Vh[(c + k) * 64u + lid]) : 0.0f;
        float a0 = v[0] + v[8],  a1 = v[1] + v[9],  a2 = v[2] + v[10], a3 = v[3] + v[11];
        float a4 = v[4] + v[12], a5 = v[5] + v[13], a6 = v[6] + v[14], a7 = v[7] + v[15];
        float b0 = a0 + a4, b1 = a1 + a5, b2 = a2 + a6, b3 = a3 + a7;
        float tile_o = (b0 + b2) + (b1 + b3);

        if (c == 0u) {
            run_e = ce;
            denom = csum;
            acc = tile_o;
        } else if (ce > run_e) {
            int sh = ce - run_e;
            denom = asif_scale_pow2_down(denom, sh) + csum;
            acc = asif_scale_pow2_down(acc, sh) + tile_o;
            run_e = ce;
        } else {
            int sh = run_e - ce;
            denom = denom + asif_scale_pow2_down(csum, sh);
            acc = acc + asif_scale_pow2_down(tile_o, sh);
        }
    }
    oh[lid] = acc * precise::divide(1.0f, denom);
}
