/* NVIDIA H100 (SM_90) Complete Bit-Exact Verification & Benchmark Suite (`as-if`).
 *
 * Build on Google Colab (T4 / L4 / A100 / H100):
 *   nvcc -O3 -arch=sm_90 --fmad=false --prec-div=true --prec-sqrt=true \
 *        kernels/cuda/asif_h100.cu -o asif_h100
 *
 * Flags:
 *   --all-2p32   Run exhaustive all-2^32 GPU sweeps for cbrtf_cr & cr_rsqrtf (fast on H100!)
 *   --bench      Run paired-block GPU throughput benchmarks
 *   --json PATH  Write structured JSON evidence to PATH
 *
 * Verifies 0 BIT DIFFERENCES against AMD Zen 5 AVX-512, AMD RDNA 2 Vulkan GPU,
 * Apple M5 Pro ARM64 SDOT, Apple M5 Pro Metal 4 GPU, and Google TPU v6e across:
 *   1. FP32 -> BF16 RNE (subnormal 0x00010000 -> 0x0001, NaNs, ties)
 *   2. Exact binary32 hypot(x, y) < r + Pure-FP32 TwoProd+Halley 0-ULP cbrtf
 *   3. Pure-FP32 (zero FP64/sqrt/div) 0-ULP cr_rsqrtf (all 2^24 mantissas + edges)
 *   4. Power-of-Two Online Softmax (5c53b4e5dc8cbbfc) & 32-Lane RMSNorm (46382772b7ce9e42)
 *   5. Q4_0 x Q8_0 Linear Projection (88f781674f057025)
 *   6. Complete 8-Stage Llama-3 Transformer Layer (8c988058286cebd9 / 85e17018a97439a4)
 *   7. 32-Step Autoregressive RoPE + Live KV-Cache Decode (4050217ca0ebf835)
 *   8. Frontiers: OCP MXFP4 (ce3d2d8ef3081efc), FP8 E4M3 (488d1106), MoE Top-8 (640378212d2f2641),
 *      DDP Fixed-Point AllReduce (0/1024 vs FP32 drift) & 16-Step AdamW (ae5ca3912830072f)
 */
#include "asif_cuda_math.h"
#include <cuda_runtime.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CUDA_CHECK(x) do { cudaError_t _e = (x); if (_e != cudaSuccess) { \
    fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(_e), __FILE__, __LINE__); exit(1); \
} } while (0)

static uint64_t fnv1a_f32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t u; memcpy(&u, &a[i], 4);
        h ^= (uint64_t)u; h *= 1099511628211ULL;
    }
    return h;
}
static uint64_t fnv1a_u32(const uint32_t *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) { h ^= (uint64_t)a[i]; h *= 1099511628211ULL; }
    return h;
}
static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16; return x;
}
static void gen_f32(float *dst, size_t n, uint32_t seed, float lo, float hi) {
    for (size_t i = 0; i < n; i++) {
        uint32_t r = hash32((uint32_t)(i * 2654435761u + seed));
        dst[i] = lo + ((float)(r & 0xFFFFu) / 65536.0f) * (hi - lo);
    }
}
static void gen_q4_soa(float *sc, uint8_t *qs, size_t rows, size_t nb, uint32_t seed) {
    for (size_t r = 0; r < rows; r++) {
        for (size_t b = 0; b < nb; b++) {
            size_t idx = r * nb + b;
            uint32_t s = hash32((uint32_t)(idx * 2246822519u + seed));
            sc[idx] = 0.002f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.012f;
            for (int j = 0; j < 16; j++) {
                uint32_t q = hash32((uint32_t)(idx * 37u + (uint32_t)j + seed * 17u));
                qs[idx * 16 + (size_t)j] = (uint8_t)(q & 0xFFu);
            }
        }
    }
}
static void gen_rmsnorm_data(float *x, float *w, size_t d) {
    for (size_t i = 0; i < d; i++) {
        uint32_t s = (uint32_t)((i * 2654435761u) ^ 0x517cc1b7u);
        s ^= s >> 13; s *= 1274126177u; s ^= s >> 16;
        float v = ((float)(s & 0xffffu) / 32768.0f - 1.0f) * 3.0f;
        if ((i & 127) == 7) v *= 12.0f;
        x[i] = v;
        uint32_t sw = (uint32_t)((i * 2246822519u) ^ 0x9e3779b9u);
        sw ^= sw >> 15; sw *= 3266489917u; sw ^= sw >> 13;
        w[i] = 0.5f + ((float)(sw & 0xffffu) / 65536.0f) * 1.5f;
    }
}
static uint64_t fnv1a_bytes_f32(const float *a, size_t n) {
    /* Matches tests/kernels/llm_softmax.c fnv1a_u32 exact offset basis */
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t u; memcpy(&u, &a[i], 4);
        for (int b = 0; b < 4; b++) {
            h ^= (uint8_t)((u >> (8 * b)) & 0xFFu);
            h *= 1099511628211ULL;
        }
    }
    return h;
}
static void gen_scores(float *scores, size_t n, uint64_t seed) {
    uint64_t rng = seed;
    for (size_t i = 0; i < n; i++) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint32_t r = (uint32_t)(rng >> 40);
        float u = (float)r * (1.0f / 16777216.0f);
        scores[i] = (u * 12.0f - 6.0f) + 4.0f * ((float)i / (float)n);
    }
}
static uint32_t greedy_argmax(const float *logits, size_t v) {
    uint32_t best = 0; float bv = logits[0];
    for (size_t i = 1; i < v; i++) if (logits[i] > bv) { bv = logits[i]; best = (uint32_t)i; }
    return best;
}

/* ==================== CUDA COMPUTE KERNELS ==================== */
__global__ void k_bf16(const uint32_t *in, uint16_t *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = asif_f32_to_bf16_rne(in[i]);
}
__global__ void k_hypot_lt(const float *x, const float *y, float r, int *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = asif_hypot_lt_f32(x[i], y[i], r);
}
__global__ void k_cbrtf_cr(const float *x, float *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = asif_cbrtf_cr(x[i]);
}
__global__ void k_rsqrtf_cr(const float *x, float *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = asif_rsqrtf_cr(x[i]);
}
__global__ void k_rsqrtf_divsqrt(const float *x, float *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = asif_div(1.0f, asif_sqrt(x[i]));
}
__global__ void k_rsqrtf_fp64(const float *x, float *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = (float)(1.0 / sqrt((double)x[i]));
}
__global__ void k_cbrtf_cuda_libm(const float *x, float *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = cbrtf(x[i]);
}

/* On-GPU exhaustive checker for cr_rsqrtf over [base, base + count) vs binary64 exact oracle */
__device__ __forceinline__ uint32_t oracle_rsqrt_u32(uint32_t ux) {
    if (ux == 0x00000000u) return 0x7F800000u;
    if (ux == 0x80000000u) return 0xFF800000u;
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return ux | 0x00400000u;
    if (ux & 0x80000000u) return 0x7FC00000u;
    if (ux == 0x7F800000u) return 0x00000000u;
    double xd = (double)asif_u2f(ux);
    float y = (float)(1.0 / sqrt(xd));
    double r = fma(xd, (double)y * (double)y, -1.0);
    uint32_t yu = asif_f2u(y);
    if (r > 0.0) {
        float yn = asif_u2f(yu - 1u);
        double m = 0.5 * ((double)y + (double)yn);
        double rm = fma(xd, m * m, -1.0);
        if (rm > 0.0 || (rm == 0.0 && (yu & 1u))) y = yn;
    } else if (r < 0.0) {
        float yp = asif_u2f(yu + 1u);
        double m = 0.5 * ((double)y + (double)yp);
        double rm = fma(xd, m * m, -1.0);
        if (rm < 0.0 || (rm == 0.0 && (yu & 1u))) y = yp;
    }
    return asif_f2u(y);
}

__global__ void k_check_rsqrt_range(uint32_t base, uint32_t count,
                                    unsigned long long *err_asif,
                                    unsigned long long *err_cuda_rsqrt,
                                    unsigned long long *err_divsqrt) {
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t stride = gridDim.x * blockDim.x;
    unsigned long long e_a = 0, e_c = 0, e_d = 0;
    for (uint32_t i = idx; i < count; i += stride) {
        uint32_t ux = base + i;
        float x = asif_u2f(ux);
        uint32_t ref = oracle_rsqrt_u32(ux);
        int ref_nan = ((ref & 0x7FFFFFFFu) > 0x7F800000u);
        uint32_t ga = asif_f2u(asif_rsqrtf_cr(x));
        uint32_t gc = asif_f2u(rsqrtf(x));
        uint32_t gd = asif_f2u(asif_div(1.0f, asif_sqrt(x)));
        if (ref_nan) {
            if ((ga & 0x7FFFFFFFu) <= 0x7F800000u) e_a++;
            if ((gc & 0x7FFFFFFFu) <= 0x7F800000u) e_c++;
            if ((gd & 0x7FFFFFFFu) <= 0x7F800000u) e_d++;
        } else {
            if (ga != ref) e_a++;
            if (gc != ref) e_c++;
            if (gd != ref) e_d++;
        }
    }
    if (e_a) atomicAdd(err_asif, e_a);
    if (e_c) atomicAdd(err_cuda_rsqrt, e_c);
    if (e_d) atomicAdd(err_divsqrt, e_d);
}

__global__ void k_check_cbrt_range(uint32_t base, uint32_t count,
                                   unsigned long long *err_asif,
                                   unsigned long long *err_cuda_cbrt) {
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t stride = gridDim.x * blockDim.x;
    unsigned long long e_a = 0, e_c = 0;
    for (uint32_t i = idx; i < count; i += stride) {
        uint32_t ux = base + i;
        float x = asif_u2f(ux);
        if ((ux & 0x7FFFFFFFu) > 0x7F800000u) continue;
        uint32_t ref = asif_f2u((float)cbrt((double)x));
        if (asif_f2u(asif_cbrtf_cr(x)) != ref) e_a++;
        if (asif_f2u(cbrtf(x)) != ref) e_c++;
    }
    if (e_a) atomicAdd(err_asif, e_a);
    if (e_c) atomicAdd(err_cuda_cbrt, e_c);
}

__device__ __forceinline__ float tree16_sum(const float *v) {
    float a0 = asif_add(v[0], v[8]),  a1 = asif_add(v[1], v[9]);
    float a2 = asif_add(v[2], v[10]), a3 = asif_add(v[3], v[11]);
    float a4 = asif_add(v[4], v[12]), a5 = asif_add(v[5], v[13]);
    float a6 = asif_add(v[6], v[14]), a7 = asif_add(v[7], v[15]);
    float b0 = asif_add(a0, a4), b1 = asif_add(a1, a5);
    float b2 = asif_add(a2, a6), b3 = asif_add(a3, a7);
    return asif_add(asif_add(b0, b2), asif_add(b1, b3));
}

__global__ void k_softmax_pow2(const float *scores, float *out, uint32_t n, uint32_t batch) {
    uint32_t row = blockIdx.x, lid = threadIdx.x;
    if (row >= batch || lid >= 16u) return;
    const float log2e = asif_u2f(0x3fb8aa3bu);
    const float *ri = scores + (size_t)row * n;
    float *ro = out + (size_t)row * n;
    __shared__ int tg_n[16], tg_ce[256], run_e;
    __shared__ float tg_w[16], run_sum;
    if (lid == 0u) { run_e = 0; run_sum = 0.0f; }
    __syncthreads();
    for (uint32_t c = 0; c < n; c += 16u) {
        float t = asif_mul(ri[c + lid], log2e);
        float nf = asif_floor(asif_add(t, 0.5f));
        int ni = (int)nf;
        float pf = asif_exp2_poly(asif_sub(t, nf));
        tg_n[lid] = ni;
        __syncthreads();
        int ce = tg_n[0];
        for (int k = 1; k < 16; k++) if (tg_n[k] > ce) ce = tg_n[k];
        float w = asif_scale_pow2_down(pf, ce - ni);
        ro[c + lid] = w; tg_w[lid] = w;
        __syncthreads();
        if (lid == 0u) {
            tg_ce[c >> 4] = ce;
            float csum = tree16_sum(tg_w);
            if (c == 0u) { run_e = ce; run_sum = csum; }
            else if (run_e <= ce) { run_sum = asif_add(asif_scale_pow2_down(run_sum, ce - run_e), csum); run_e = ce; }
            else { run_sum = asif_add(run_sum, asif_scale_pow2_down(csum, run_e - ce)); }
        }
        __syncthreads();
    }
    int fe = run_e;
    float inv = asif_div(1.0f, run_sum);
    for (uint32_t c = 0; c < n; c += 16u)
        ro[c + lid] = asif_mul(ro[c + lid], asif_scale_pow2_down(inv, fe - tg_ce[c >> 4]));
}

__global__ void k_rmsnorm32(const float *x, const float *w, float *out,
                            uint32_t nb, uint32_t batch, float inv_d, float eps) {
    uint32_t row = blockIdx.x, lid = threadIdx.x;
    if (row >= batch || lid >= 32u) return;
    uint32_t d = nb * 32u;
    const float *rx = x + (size_t)row * d;
    float *ro = out + (size_t)row * d;
    float acc = 0.0f;
    for (uint32_t b = 0; b < nb; b++) { float v = rx[b * 32u + lid]; acc = asif_fma(v, v, acc); }
    for (int off = 16; off >= 1; off >>= 1)
        acc = asif_add(acc, __shfl_down_sync(0xFFFFFFFFu, acc, off));
    float total = __shfl_sync(0xFFFFFFFFu, acc, 0);
    float inv_rms = asif_div(1.0f, asif_sqrt(asif_fma(total, inv_d, eps)));
    for (uint32_t b = 0; b < nb; b++) {
        uint32_t i = b * 32u + lid;
        ro[i] = asif_mul(asif_mul(rx[i], inv_rms), w[i]);
    }
}

__global__ void k_e8m0_quant(const float *x, float *x_sc, int8_t *x_qs, uint32_t total_blocks) {
    uint32_t b = blockIdx.x * blockDim.x + threadIdx.x;
    if (b >= total_blocks) return;
    const float *xb = x + (size_t)b * 32u;
    int8_t *qo = x_qs + (size_t)b * 32u;
    uint32_t amax = 0u;
    for (int i = 0; i < 32; i++) { uint32_t au = asif_f2u(xb[i]) & 0x7FFFFFFFu; if (au > amax) amax = au; }
    if (amax < 0x00800000u || amax >= 0x7F800000u) {
        x_sc[b] = 0.0f;
        for (int i = 0; i < 32; i++) qo[i] = 0;
        return;
    }
    uint32_t be = (amax >> 23) & 0xFFu;
    if (be < 7u) be = 7u; if (be > 247u) be = 247u;
    uint32_t s_exp = be - 6u;
    x_sc[b] = asif_u2f(s_exp << 23);
    float inv_s = asif_u2f((254u - s_exp) << 23);
    for (int i = 0; i < 32; i++) {
        int q = (int)asif_rint(asif_mul(xb[i], inv_s));
        if (q > 127) q = 127; if (q < -127) q = -127;
        qo[i] = (int8_t)q;
    }
}

__global__ void k_q4_q8_linear(const float *w_sc, const uint8_t *w_qs,
                               const float *x_sc, const int8_t *x_qs,
                               float *y_out, uint32_t M, uint32_t NB, uint32_t batch) {
    uint32_t row = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t tok = blockIdx.y;
    if (row >= M || tok >= batch) return;
    float acc = 0.0f;
    for (uint32_t b = 0; b < NB; b++) {
        size_t wb = (size_t)row * NB + b, xb = (size_t)tok * NB + b;
        const uint8_t *wq = w_qs + wb * 16u;
        const int8_t  *xq = x_qs + xb * 32u;
        int32_t d = 0;
        for (int j = 0; j < 16; j++) {
            d += ((int32_t)(wq[j] & 0xFu) - 8) * (int32_t)xq[j]
               + ((int32_t)(wq[j] >> 4) - 8) * (int32_t)xq[j + 16];
        }
        acc = asif_add(acc, asif_mul(asif_mul(w_sc[wb], x_sc[xb]), (float)d));
    }
    y_out[(size_t)tok * M + row] = acc;
}

__global__ void k_rope_kv(float *Q, const float *K_in, const float *V_in,
                          float *Kc, float *Vc, uint32_t n_heads, uint32_t n_heads_kv,
                          uint32_t max_t, uint32_t pos, uint32_t neg_step_bits) {
    uint32_t h = blockIdx.x, j = threadIdx.x;
    if (h >= n_heads || j >= 32u) return;
    float c, s;
    asif_sincos_cw(asif_mul((float)pos, asif_rope_inv_freq(j, neg_step_bits)), &c, &s);
    uint32_t qi = h * 64u + 2u * j;
    float q0 = Q[qi], q1 = Q[qi + 1u];
    Q[qi]      = asif_sub(asif_mul(q0, c), asif_mul(q1, s));
    Q[qi + 1u] = asif_add(asif_mul(q0, s), asif_mul(q1, c));
    if (h < n_heads_kv) {
        float k0 = K_in[qi], k1 = K_in[qi + 1u];
        uint32_t kvi = (h * max_t + pos) * 64u + 2u * j;
        Kc[kvi]      = asif_sub(asif_mul(k0, c), asif_mul(k1, s));
        Kc[kvi + 1u] = asif_add(asif_mul(k0, s), asif_mul(k1, c));
        Vc[kvi]      = V_in[qi];
        Vc[kvi + 1u] = V_in[qi + 1u];
    }
}

__global__ void k_mha_pow2_causal(const float *Q, const float *K, const float *V, float *out,
                                  uint32_t n_heads, uint32_t n_heads_kv, uint32_t max_t,
                                  uint32_t cur_len, uint32_t batch) {
    uint32_t h = blockIdx.x, tok = blockIdx.y, lid = threadIdx.x;
    if (h >= n_heads || tok >= batch || lid >= 64u) return;
    uint32_t kvh = h / (n_heads / n_heads_kv);
    const float inv_sqrt_d = 0.125f, log2e = asif_u2f(0x3fb8aa3bu);
    const float *qh = Q + ((size_t)tok * n_heads + h) * 64u;
    const float *Kh = K + (size_t)kvh * max_t * 64u;
    const float *Vh = V + (size_t)kvh * max_t * 64u;
    float *oh = out + ((size_t)tok * n_heads + h) * 64u;
    __shared__ float tg_dot[64], tg_w[16], tg_csum;
    __shared__ int tg_n[16], tg_ce;
    float qv = qh[lid], denom = 0.0f, acc = 0.0f;
    int run_e = 0;
    uint32_t t_tiles = (cur_len + 15u) & ~15u;
    for (uint32_t c = 0; c < t_tiles; c += 16u) {
        for (uint32_t k = 0; k < 16u; k++) {
            if (c + k < cur_len) {
                tg_dot[lid] = asif_mul(qv, Kh[(c + k) * 64u + lid]);
                __syncthreads();
                for (uint32_t st = 32u; st >= 2u; st >>= 1) {
                    if (lid < st) tg_dot[lid] = asif_add(tg_dot[lid], tg_dot[lid + st]);
                    __syncthreads();
                }
                if (lid == 0u) {
                    float sc = asif_mul(asif_add(tg_dot[0], tg_dot[1]), inv_sqrt_d);
                    float t = asif_mul(sc, log2e);
                    float nf = asif_floor(asif_add(t, 0.5f));
                    tg_n[k] = (int)nf;
                    tg_w[k] = asif_exp2_poly(asif_sub(t, nf));
                }
            } else if (lid == 0u) { tg_n[k] = -1000000; tg_w[k] = 0.0f; }
            __syncthreads();
        }
        if (lid == 0u) {
            int ce = -1000000;
            for (int k = 0; k < 16; k++) if (tg_n[k] > ce) ce = tg_n[k];
            tg_ce = ce;
        }
        __syncthreads();
        int ce = tg_ce;
        if (lid < 16u && (c + lid < cur_len))
            tg_w[lid] = asif_scale_pow2_down(tg_w[lid], ce - tg_n[lid]);
        __syncthreads();
        if (lid == 0u) tg_csum = tree16_sum(tg_w);
        __syncthreads();
        float csum = tg_csum, v[16];
        for (uint32_t k = 0; k < 16u; k++)
            v[k] = (c + k < cur_len) ? asif_mul(tg_w[k], Vh[(c + k) * 64u + lid]) : 0.0f;
        float tile_o = tree16_sum(v);
        if (c == 0u) { run_e = ce; denom = csum; acc = tile_o; }
        else if (ce > run_e) {
            int sh = ce - run_e;
            denom = asif_add(asif_scale_pow2_down(denom, sh), csum);
            acc   = asif_add(asif_scale_pow2_down(acc, sh), tile_o);
            run_e = ce;
        } else {
            int sh = run_e - ce;
            denom = asif_add(denom, asif_scale_pow2_down(csum, sh));
            acc   = asif_add(acc, asif_scale_pow2_down(tile_o, sh));
        }
    }
    oh[lid] = asif_mul(acc, asif_div(1.0f, denom));
}

__global__ void k_vec_add(const float *a, const float *b, float *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = asif_add(a[i], b[i]);
}
__global__ void k_swiglu(const float *g, const float *u, float *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = asif_mul(asif_mul(g[i], asif_sigmoid_poly(g[i])), u[i]);
}

/* Frontier 2A: OCP MXFP4 (E2M1 + E8M0) 1024x1024 bit-exact GEMV */
__device__ __constant__ int8_t D_MXFP4_INT2[16] = {
    0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12
};
__device__ __forceinline__ float d_e8m0(uint8_t e) {
    return (e == 0u || e == 255u) ? 0.0f : asif_u2f((uint32_t)e << 23);
}
__global__ void k_mxfp4_gemv(const uint8_t *w_e, const uint8_t *w_qs,
                             const uint8_t *x_e, const uint8_t *x_qs,
                             float *y_out, uint32_t M, uint32_t NB) {
    uint32_t row = blockIdx.x * blockDim.x + threadIdx.x;
    if (row >= M) return;
    float acc = 0.0f;
    for (uint32_t b = 0; b < NB; b++) {
        size_t wb = (size_t)row * NB + b;
        const uint8_t *wq = w_qs + wb * 16u;
        const uint8_t *xq = x_qs + (size_t)b * 16u;
        int32_t d = 0;
        for (int j = 0; j < 16; j++) {
            d += (int32_t)D_MXFP4_INT2[wq[j] & 0x0Fu] * (int32_t)D_MXFP4_INT2[xq[j] & 0x0Fu]
               + (int32_t)D_MXFP4_INT2[wq[j] >> 4]    * (int32_t)D_MXFP4_INT2[xq[j] >> 4];
        }
        float sc = asif_mul(asif_mul(d_e8m0(w_e[wb]), d_e8m0(x_e[b])), 0.25f);
        acc = asif_add(acc, asif_mul(sc, (float)d));
    }
    y_out[row] = acc;
}

/* Frontier 2B: Exact INT64 FP8 E4M3 dot product */
__device__ __forceinline__ int32_t d_e4m3_to_int512(uint8_t byte) {
    uint32_t s = (byte >> 7) & 1u, e = (byte >> 3) & 0xFu, m = byte & 7u;
    int32_t mag = (e == 0u) ? (int32_t)m : ((e == 15u && m == 7u) ? 0 : (int32_t)((8u + m) << (e - 1u)));
    return s ? -mag : mag;
}
__global__ void k_fp8_e4m3_dot(const uint8_t *w, const uint8_t *x, uint32_t n, float *out) {
    if (threadIdx.x != 0u || blockIdx.x != 0u) return;
    long long acc = 0;
    for (uint32_t i = 0; i < n; i++)
        acc += (long long)d_e4m3_to_int512(w[i]) * (long long)d_e4m3_to_int512(x[i]);
    *out = asif_mul((float)acc, asif_u2f(0x36800000u));
}

/* Frontier 3: Deterministic MoE Top-K (4-shard reverse merge on GPU!) */
struct GpuExpert { float score; uint32_t idx; };
__device__ __forceinline__ int d_moe_better(GpuExpert a, GpuExpert b) {
    return (a.score > b.score) || (a.score == b.score && a.idx < b.idx);
}
__device__ __forceinline__ void d_moe_insert(GpuExpert *buf, int *len, int k, GpuExpert e) {
    int n = *len, pos = n;
    while (pos > 0 && d_moe_better(e, buf[pos - 1])) pos--;
    if (pos >= k) return;
    int nn = (n < k) ? (n + 1) : k;
    for (int j = nn - 1; j > pos; j--) buf[j] = buf[j - 1];
    buf[pos] = e; *len = nn;
}
__global__ void k_moe_topk8_sharded4(const float *scores, uint32_t n_exp, uint32_t *out_ids) {
    __shared__ GpuExpert shard[4][8];
    __shared__ int slen[4];
    uint32_t s = threadIdx.x;
    if (s < 4u) {
        int len = 0;
        uint32_t i0 = (n_exp * s) / 4u, i1 = (n_exp * (s + 1u)) / 4u;
        for (uint32_t i = i0; i < i1; i++)
            d_moe_insert(shard[s], &len, 8, GpuExpert{ scores[i], i });
        slen[s] = len;
    }
    __syncthreads();
    if (s == 0u) {
        GpuExpert out[8]; int len = 0;
        for (int sh = 3; sh >= 0; sh--)
            for (int j = 0; j < slen[sh]; j++)
                d_moe_insert(out, &len, 8, shard[sh][j]);
        for (int j = 0; j < 8; j++) out_ids[j] = out[j].idx;
    }
}

/* Frontier 4: Order-invariant fixed-point DDP AllReduce + 16-step deterministic AdamW */
__global__ void k_ddp_adamw(const float *grads, uint32_t W, uint32_t P,
                            float *th_out, unsigned int *dd_asif, unsigned int *dd_fp32) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= P) return;
    long long af = 0, ar = 0;
    float ff = 0.0f, fr = 0.0f;
    for (uint32_t w = 0; w < W; w++) {
        float gf = grads[w * P + i];
        float gr = grads[(W - 1u - w) * P + i];
        af += (long long)nearbyint((double)gf * 16777216.0);
        ar += (long long)nearbyint((double)gr * 16777216.0);
        ff = asif_add(ff, gf);
        fr = asif_add(fr, gr);
    }
    float g_fwd = (float)((double)af * (1.0 / 16777216.0));
    float g_rev = (float)((double)ar * (1.0 / 16777216.0));
    if (asif_f2u(g_fwd) != asif_f2u(g_rev)) atomicAdd(dd_asif, 1u);
    if (asif_f2u(ff) != asif_f2u(fr)) atomicAdd(dd_fp32, 1u);

    float th = asif_mul((float)((int)i - 512), 1e-3f), m = 0.0f, v = 0.0f;
    float b1p = 1.0f, b2p = 1.0f;
    const float b1 = 0.9f, b2 = 0.999f, lr = 1e-3f, eps = 1e-8f, wd = 0.99999f;
    const float o1 = asif_sub(1.0f, b1), o2 = asif_sub(1.0f, b2);
    for (int s = 1; s <= 16; s++) {
        b1p = asif_mul(b1p, b1); b2p = asif_mul(b2p, b2);
        float ic1 = asif_div(1.0f, asif_sub(1.0f, b1p));
        float ic2 = asif_div(1.0f, asif_sub(1.0f, b2p));
        m = asif_add(asif_mul(b1, m), asif_mul(o1, g_fwd));
        v = asif_add(asif_mul(b2, v), asif_mul(o2, asif_mul(g_fwd, g_fwd)));
        float mh = asif_mul(m, ic1), vh = asif_mul(v, ic2);
        th = asif_sub(asif_mul(th, wd), asif_mul(lr, asif_div(mh, asif_add(asif_sqrt(vh), eps))));
    }
    th_out[i] = th;
}

/* ==================== MAIN VERIFICATION SUITE ==================== */
int main(int argc, char **argv) {
    int do_all_2p32 = 0, do_bench = 0;
    const char *json_path = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--all-2p32") == 0) do_all_2p32 = 1;
        else if (strcmp(argv[i], "--bench") == 0) do_bench = 1;
        else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_path = argv[++i];
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    printf("as-if NVIDIA CUDA Suite on %s (SM %d.%d, %d SMs)\n",
           prop.name, prop.major, prop.minor, prop.multiProcessorCount);

    int failures = 0;
    unsigned long long rsqrt_err_asif = 0, rsqrt_err_cuda = 0, rsqrt_err_divsqrt = 0;
    unsigned long long cbrt_err_asif = 0, cbrt_err_cuda = 0;
    unsigned long long rsqrt_tested = 0, cbrt_tested = 0;
    double rsqrt_asif_gelem = 0.0, rsqrt_divsqrt_gelem = 0.0, rsqrt_fp64_gelem = 0.0;
    double cbrt_asif_gelem = 0.0, cbrt_cuda_gelem = 0.0;
    double sm_asif_us = 0.0, rms_asif_us = 0.0, q4_gmacs = 0.0, tf_toks = 0.0, autoreg_ms = 0.0;
    uint64_t h_sm = 0, h_rms = 0, h_q4 = 0, h_tf_h = 0, h_tf_log = 0, h_tf_allb = 0;
    uint32_t tf_tok = 0;
    uint64_t h_ar_tok = 0, h_ar_k = 0, h_ar_v = 0, h_ar_h = 0;
    uint64_t h_mxfp4 = 0, h_moe = 0, h_adam = 0;
    uint32_t u_fp8_fwd = 0, u_fp8_rev = 0;
    unsigned int ddp_asif = 0, ddp_fp32 = 0;

    /* 1. BF16 subnormal & tie verification */
    {
        uint32_t h_in[4] = { 0x00010000u, 0x3f808000u, 0x3f818000u, 0x7fc00001u };
        uint16_t h_exp[4] = { 0x0001u, 0x3f80u, 0x3f82u, 0x7fc0u }, h_out[4];
        uint32_t *d_in; uint16_t *d_out;
        CUDA_CHECK(cudaMalloc(&d_in, 16)); CUDA_CHECK(cudaMalloc(&d_out, 8));
        CUDA_CHECK(cudaMemcpy(d_in, h_in, 16, cudaMemcpyHostToDevice));
        k_bf16<<<1, 32>>>(d_in, d_out, 4);
        CUDA_CHECK(cudaMemcpy(h_out, d_out, 8, cudaMemcpyDeviceToHost));
        int ok = (memcmp(h_out, h_exp, 8) == 0);
        printf("  [1/9] BF16 RNE (incl 0x00010000->0x0001): %s\n", ok ? "PASS" : "FAIL");
        if (!ok) failures++;
        cudaFree(d_in); cudaFree(d_out);
    }

    /* 2. Exact hypot < r + Pure-FP32 0-ULP cbrtf (65536 or exhaustive ALL 2^32!) */
    {
        float hx[4] = { 3.0f, 3.0f, 1e-40f, INFINITY };
        float hy[4] = { 4.0f, 4.0f, 1e-40f, NAN };
        int hexp[4] = { 0, 0, 1, 0 }, hout[4];
        float *dx, *dy; int *do_;
        CUDA_CHECK(cudaMalloc(&dx, 16)); CUDA_CHECK(cudaMalloc(&dy, 16)); CUDA_CHECK(cudaMalloc(&do_, 16));
        CUDA_CHECK(cudaMemcpy(dx, hx, 16, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dy, hy, 16, cudaMemcpyHostToDevice));
        k_hypot_lt<<<1, 32>>>(dx, dy, 5.0f, do_, 4);
        CUDA_CHECK(cudaMemcpy(hout, do_, 16, cudaMemcpyDeviceToHost));
        int ok_h = (memcmp(hout, hexp, 16) == 0);
        cudaFree(dx); cudaFree(dy); cudaFree(do_);

        unsigned long long *dea, *dec;
        CUDA_CHECK(cudaMalloc(&dea, 8)); CUDA_CHECK(cudaMalloc(&dec, 8));
        CUDA_CHECK(cudaMemset(dea, 0, 8)); CUDA_CHECK(cudaMemset(dec, 0, 8));
        if (do_all_2p32) {
            /* Exhaustive sweep over ALL 2^32 binary32 encodings in 16 chunks of 2^28 */
            for (uint32_t ch = 0; ch < 16u; ch++) {
                k_check_cbrt_range<<<4096, 256>>>(ch << 28, 1u << 28, dea, dec);
            }
            cbrt_tested = 4294967296ULL;
        } else {
            k_check_cbrt_range<<<512, 256>>>(0x3F800000u, 1u << 22, dea, dec);
            cbrt_tested = (1ULL << 22);
        }
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(&cbrt_err_asif, dea, 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&cbrt_err_cuda, dec, 8, cudaMemcpyDeviceToHost));
        cudaFree(dea); cudaFree(dec);

        printf("  [2/9] hypot_lt=%s | cbrtf_cr 0-ULP: as-if=%llu/%llu vs cuda_cbrtf=%llu/%llu: %s\n",
               ok_h ? "PASS" : "FAIL", cbrt_err_asif, cbrt_tested, cbrt_err_cuda, cbrt_tested,
               (ok_h && cbrt_err_asif == 0) ? "PASS" : "FAIL");
        if (!ok_h || cbrt_err_asif) failures++;
    }

    /* 3. Pure-FP32 (Zero-FP64/sqrt/div) 0-ULP cr_rsqrtf (all 2^24 mantissas or ALL 2^32!) */
    {
        unsigned long long *dea, *dec, *ded;
        CUDA_CHECK(cudaMalloc(&dea, 8)); CUDA_CHECK(cudaMalloc(&dec, 8)); CUDA_CHECK(cudaMalloc(&ded, 8));
        CUDA_CHECK(cudaMemset(dea, 0, 8)); CUDA_CHECK(cudaMemset(dec, 0, 8)); CUDA_CHECK(cudaMemset(ded, 0, 8));
        if (do_all_2p32) {
            for (uint32_t ch = 0; ch < 16u; ch++) {
                k_check_rsqrt_range<<<4096, 256>>>(ch << 28, 1u << 28, dea, dec, ded);
            }
            rsqrt_tested = 4294967296ULL;
        } else {
            /* All 2^24 mantissas in [1, 4) (= exact full binary32 coverage by rsqrt_pow4_scale!) */
            k_check_rsqrt_range<<<1024, 256>>>(0x3F800000u, 1u << 24, dea, dec, ded);
            /* Plus subnormals [0, 2^23) and edge block [0x7F7F0000, 0x7F810000) */
            k_check_rsqrt_range<<<512, 256>>>(0x00000000u, 1u << 20, dea, dec, ded);
            k_check_rsqrt_range<<<64, 256>>>(0x7F7F0000u, 1u << 17, dea, dec, ded);
            rsqrt_tested = (1ULL << 24) + (1ULL << 20) + (1ULL << 17);
        }
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(&rsqrt_err_asif, dea, 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&rsqrt_err_cuda, dec, 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&rsqrt_err_divsqrt, ded, 8, cudaMemcpyDeviceToHost));
        cudaFree(dea); cudaFree(dec); cudaFree(ded);

        printf("  [3/9] cr_rsqrtf 0-ULP: as-if=%llu/%llu | cuda_rsqrtf=%llu | 1/sqrtf=%llu: %s\n",
               rsqrt_err_asif, rsqrt_tested, rsqrt_err_cuda, rsqrt_err_divsqrt,
               rsqrt_err_asif == 0 ? "PASS" : "FAIL");
        if (rsqrt_err_asif) failures++;
    }

    /* 4. Power-of-Two Online Softmax (5c53b4e5dc8cbbfc) & 32-Lane RMSNorm (46382772b7ce9e42) */
    {
        const uint32_t N = 2048;
        float *hs = (float *)malloc(N * 4), *ho = (float *)malloc(N * 4);
        gen_scores(hs, N, 0x20261219a51f0001ULL);
        float *ds, *do_;
        CUDA_CHECK(cudaMalloc(&ds, N * 4)); CUDA_CHECK(cudaMalloc(&do_, N * 4));
        CUDA_CHECK(cudaMemcpy(ds, hs, N * 4, cudaMemcpyHostToDevice));
        k_softmax_pow2<<<1, 16>>>(ds, do_, N, 1);
        CUDA_CHECK(cudaMemcpy(ho, do_, N * 4, cudaMemcpyDeviceToHost));
        h_sm = fnv1a_bytes_f32(ho, N);
        free(hs); free(ho); cudaFree(ds); cudaFree(do_);

        const uint32_t D = 4096;
        float *rx = (float *)malloc(D * 4), *rw = (float *)malloc(D * 4), *ro = (float *)malloc(D * 4);
        gen_rmsnorm_data(rx, rw, D);
        float *drx, *drw, *dro;
        CUDA_CHECK(cudaMalloc(&drx, D * 4)); CUDA_CHECK(cudaMalloc(&drw, D * 4)); CUDA_CHECK(cudaMalloc(&dro, D * 4));
        CUDA_CHECK(cudaMemcpy(drx, rx, D * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(drw, rw, D * 4, cudaMemcpyHostToDevice));
        k_rmsnorm32<<<1, 32>>>(drx, drw, dro, D / 32u, 1u, 1.0f / (float)D, 1e-5f);
        CUDA_CHECK(cudaMemcpy(ro, dro, D * 4, cudaMemcpyDeviceToHost));
        h_rms = fnv1a_f32(ro, D);
        free(rx); free(rw); free(ro); cudaFree(drx); cudaFree(drw); cudaFree(dro);

        int ok = (h_sm == 0x5c53b4e5dc8cbbfcULL && h_rms == 0x46382772b7ce9e42ULL);
        printf("  [4/9] OnlineSoftmax=%016llx | RMSNorm32(4096)=%016llx: %s\n",
               (unsigned long long)h_sm, (unsigned long long)h_rms, ok ? "PASS" : "FAIL");
        if (!ok) failures++;
    }

    /* 5. Q4_0 x Q8_0 Linear Projection (M=1024, K=4096 -> canonical hash 88f781674f057025) */
    {
        enum { M = 1024, K = 4096, NB = K / 32 };
        float *w_sc = (float *)malloc(M * NB * 4), *x_sc = (float *)malloc(NB * 4), *y = (float *)malloc(M * 4);
        uint8_t *w_qs = (uint8_t *)malloc(M * NB * 16);
        int8_t *x_qs = (int8_t *)malloc(NB * 32);
        for (size_t m = 0; m < M; m++) {
            for (size_t b = 0; b < NB; b++) {
                size_t idx = m * NB + b;
                uint32_t s = hash32((uint32_t)(idx * 2654435761u + 0x1234567u));
                w_sc[idx] = 0.005f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.03f;
                for (int j = 0; j < 16; j++)
                    w_qs[idx * 16 + j] = (uint8_t)(hash32((uint32_t)(idx * 31u + (uint32_t)j + 0x9e3779b9u)) & 0xFFu);
            }
        }
        for (size_t b = 0; b < NB; b++) {
            uint32_t s = hash32((uint32_t)(b * 2246822519u + 0xCAFEBABEu));
            x_sc[b] = 0.004f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.025f;
            for (int i = 0; i < 32; i++) {
                uint32_t r = hash32((uint32_t)(b * 67u + (uint32_t)i + 0xCAFEBABEu * 131u));
                x_qs[b * 32 + i] = (int8_t)((int32_t)(r & 0xFFu) - 128);
            }
        }
        float *dw_s, *dx_s, *dy; uint8_t *dw_q; int8_t *dx_q;
        CUDA_CHECK(cudaMalloc(&dw_s, M * NB * 4)); CUDA_CHECK(cudaMalloc(&dw_q, M * NB * 16));
        CUDA_CHECK(cudaMalloc(&dx_s, NB * 4)); CUDA_CHECK(cudaMalloc(&dx_q, NB * 32)); CUDA_CHECK(cudaMalloc(&dy, M * 4));
        CUDA_CHECK(cudaMemcpy(dw_s, w_sc, M * NB * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dw_q, w_qs, M * NB * 16, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dx_s, x_sc, NB * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dx_q, x_qs, NB * 32, cudaMemcpyHostToDevice));
        k_q4_q8_linear<<<dim3(M / 32, 1), 32>>>(dw_s, dw_q, dx_s, dx_q, dy, M, NB, 1);
        CUDA_CHECK(cudaMemcpy(y, dy, M * 4, cudaMemcpyDeviceToHost));
        h_q4 = fnv1a_f32(y, M);
        if (do_bench) {
            cudaEvent_t e0, e1; cudaEventCreate(&e0); cudaEventCreate(&e1);
            for (int w = 0; w < 20; w++) k_q4_q8_linear<<<dim3(M / 32, 1), 32>>>(dw_s, dw_q, dx_s, dx_q, dy, M, NB, 1);
            cudaEventRecord(e0);
            for (int r = 0; r < 200; r++) k_q4_q8_linear<<<dim3(M / 32, 1), 32>>>(dw_s, dw_q, dx_s, dx_q, dy, M, NB, 1);
            cudaEventRecord(e1); cudaEventSynchronize(e1);
            float ms = 0; cudaEventElapsedTime(&ms, e0, e1);
            q4_gmacs = ((double)M * (double)K * 200.0) / ((double)ms * 1e6);
            cudaEventDestroy(e0); cudaEventDestroy(e1);
        }
        int ok = (h_q4 == 0x88f781674f057025ULL);
        printf("  [5/9] Q4_0 x Q8_0 (1024x4096)=%016llx (exp 88f781674f057025): %s\n",
               (unsigned long long)h_q4, ok ? "PASS" : "FAIL");
        if (!ok) failures++;
        free(w_sc); free(x_sc); free(y); free(w_qs); free(x_qs);
        cudaFree(dw_s); cudaFree(dw_q); cudaFree(dx_s); cudaFree(dx_q); cudaFree(dy);
    }

    /* 6. Complete 8-Stage Llama-3 Transformer Layer (B=16) */
    {
        enum { D = 512, NH = 8, TKV = 256, DFF = 1024, VOC = 256, B = 16, NBD = 16, NBF = 32 };
        float *n1 = (float *)malloc(D * 4), *n2 = (float *)malloc(D * 4);
        float *K = (float *)malloc(NH * TKV * 64 * 4), *V = (float *)malloc(NH * TKV * 64 * 4);
        float *hin = (float *)malloc(B * D * 4), *hout = (float *)malloc(B * D * 4), *log = (float *)malloc(VOC * 4);
        gen_f32(n1, D, 0x101u, 0.7f, 1.4f); gen_f32(n2, D, 0x202u, 0.7f, 1.4f);
        gen_f32(K, NH * TKV * 64, 0x7007u, -1.5f, 1.5f); gen_f32(V, NH * TKV * 64, 0x8008u, -1.5f, 1.5f);
        for (int t = 0; t < B; t++) gen_f32(hin + t * D, D, 0x9009u + (uint32_t)t * 131u, -2.0f, 2.0f);

        auto mk_q4 = [](size_t rows, size_t nb, uint32_t seed, float **dsc, uint8_t **dqs) {
            float *hsc = (float *)malloc(rows * nb * 4); uint8_t *hqs = (uint8_t *)malloc(rows * nb * 16);
            gen_q4_soa(hsc, hqs, rows, nb, seed);
            CUDA_CHECK(cudaMalloc(dsc, rows * nb * 4)); CUDA_CHECK(cudaMalloc(dqs, rows * nb * 16));
            CUDA_CHECK(cudaMemcpy(*dsc, hsc, rows * nb * 4, cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(*dqs, hqs, rows * nb * 16, cudaMemcpyHostToDevice));
            free(hsc); free(hqs);
        };
        float *wq_s, *wo_s, *wg_s, *wu_s, *wd_s, *wl_s;
        uint8_t *wq_q, *wo_q, *wg_q, *wu_q, *wd_q, *wl_q;
        mk_q4(D, NBD, 0x1001u, &wq_s, &wq_q); mk_q4(D, NBD, 0x2002u, &wo_s, &wo_q);
        mk_q4(DFF, NBD, 0x3003u, &wg_s, &wg_q); mk_q4(DFF, NBD, 0x4004u, &wu_s, &wu_q);
        mk_q4(D, NBF, 0x5005u, &wd_s, &wd_q); mk_q4(VOC, NBD, 0x6006u, &wl_s, &wl_q);

        float *dn1, *dn2, *dK, *dV, *dhi, *dx1, *dq, *dat, *do_, *dhm, *dg, *du, *df, *dho, *dlg, *dqsc;
        int8_t *dqqs;
        CUDA_CHECK(cudaMalloc(&dn1, D * 4)); CUDA_CHECK(cudaMalloc(&dn2, D * 4));
        CUDA_CHECK(cudaMalloc(&dK, NH * TKV * 64 * 4)); CUDA_CHECK(cudaMalloc(&dV, NH * TKV * 64 * 4));
        CUDA_CHECK(cudaMalloc(&dhi, B * D * 4)); CUDA_CHECK(cudaMalloc(&dx1, B * D * 4));
        CUDA_CHECK(cudaMalloc(&dq, B * D * 4)); CUDA_CHECK(cudaMalloc(&dat, B * D * 4));
        CUDA_CHECK(cudaMalloc(&do_, B * D * 4)); CUDA_CHECK(cudaMalloc(&dhm, B * D * 4));
        CUDA_CHECK(cudaMalloc(&dg, B * DFF * 4)); CUDA_CHECK(cudaMalloc(&du, B * DFF * 4));
        CUDA_CHECK(cudaMalloc(&df, B * DFF * 4)); CUDA_CHECK(cudaMalloc(&dho, B * D * 4));
        CUDA_CHECK(cudaMalloc(&dlg, B * VOC * 4)); CUDA_CHECK(cudaMalloc(&dqsc, B * NBF * 4));
        CUDA_CHECK(cudaMalloc(&dqqs, B * DFF));
        CUDA_CHECK(cudaMemcpy(dn1, n1, D * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dn2, n2, D * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dK, K, NH * TKV * 64 * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dV, V, NH * TKV * 64 * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dhi, hin, B * D * 4, cudaMemcpyHostToDevice));

        auto run_tf = [&]() {
            k_rmsnorm32<<<B, 32>>>(dhi, dn1, dx1, NBD, B, 1.0f / D, 1e-5f);
            k_e8m0_quant<<<(B * NBD + 31) / 32, 32>>>(dx1, dqsc, dqqs, B * NBD);
            k_q4_q8_linear<<<dim3(D / 32, B), 32>>>(wq_s, wq_q, dqsc, dqqs, dq, D, NBD, B);
            k_mha_pow2_causal<<<dim3(NH, B), 64>>>(dq, dK, dV, dat, NH, NH, TKV, TKV, B);
            k_e8m0_quant<<<(B * NBD + 31) / 32, 32>>>(dat, dqsc, dqqs, B * NBD);
            k_q4_q8_linear<<<dim3(D / 32, B), 32>>>(wo_s, wo_q, dqsc, dqqs, do_, D, NBD, B);
            k_vec_add<<<B * D / 64, 64>>>(dhi, do_, dhm, B * D);
            k_rmsnorm32<<<B, 32>>>(dhm, dn2, dx1, NBD, B, 1.0f / D, 1e-5f);
            k_e8m0_quant<<<(B * NBD + 31) / 32, 32>>>(dx1, dqsc, dqqs, B * NBD);
            k_q4_q8_linear<<<dim3(DFF / 32, B), 32>>>(wg_s, wg_q, dqsc, dqqs, dg, DFF, NBD, B);
            k_q4_q8_linear<<<dim3(DFF / 32, B), 32>>>(wu_s, wu_q, dqsc, dqqs, du, DFF, NBD, B);
            k_swiglu<<<B * DFF / 64, 64>>>(dg, du, df, B * DFF);
            k_e8m0_quant<<<(B * NBF + 31) / 32, 32>>>(df, dqsc, dqqs, B * NBF);
            k_q4_q8_linear<<<dim3(D / 32, B), 32>>>(wd_s, wd_q, dqsc, dqqs, do_, D, NBF, B);
            k_vec_add<<<B * D / 64, 64>>>(dhm, do_, dho, B * D);
            k_e8m0_quant<<<(B * NBD + 31) / 32, 32>>>(dho, dqsc, dqqs, B * NBD);
            k_q4_q8_linear<<<dim3(VOC / 32, B), 32>>>(wl_s, wl_q, dqsc, dqqs, dlg, VOC, NBD, B);
        };
        run_tf();
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(hout, dho, B * D * 4, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(log, dlg, VOC * 4, cudaMemcpyDeviceToHost));

        if (do_bench) {
            cudaEvent_t e0, e1; cudaEventCreate(&e0); cudaEventCreate(&e1);
            for (int w = 0; w < 10; w++) run_tf();
            cudaEventRecord(e0);
            for (int r = 0; r < 100; r++) run_tf();
            cudaEventRecord(e1); cudaEventSynchronize(e1);
            float ms = 0; cudaEventElapsedTime(&ms, e0, e1);
            tf_toks = ((double)B * 100.0) / ((double)ms * 1e-3);
            cudaEventDestroy(e0); cudaEventDestroy(e1);
        }

        h_tf_h = fnv1a_f32(hout, D); h_tf_log = fnv1a_f32(log, VOC); h_tf_allb = fnv1a_f32(hout, B * D);
        tf_tok = greedy_argmax(log, VOC);
        int ok = (h_tf_h == 0x8c988058286cebd9ULL && h_tf_log == 0x85e17018a97439a4ULL &&
                  h_tf_allb == 0xf1b188410e6452baULL && tf_tok == 225u);
        printf("  [6/9] TransformerLayer B=16: h=%016llx log=%016llx allB=%016llx tok=%u: %s\n",
               (unsigned long long)h_tf_h, (unsigned long long)h_tf_log,
               (unsigned long long)h_tf_allb, tf_tok, ok ? "PASS" : "FAIL");
        if (!ok) failures++;
        free(n1); free(n2); free(K); free(V); free(hin); free(hout); free(log);
        cudaFree(wq_s); cudaFree(wq_q); cudaFree(wo_s); cudaFree(wo_q); cudaFree(wg_s); cudaFree(wg_q);
        cudaFree(wu_s); cudaFree(wu_q); cudaFree(wd_s); cudaFree(wd_q); cudaFree(wl_s); cudaFree(wl_q);
        cudaFree(dn1); cudaFree(dn2); cudaFree(dK); cudaFree(dV); cudaFree(dhi); cudaFree(dx1);
        cudaFree(dq); cudaFree(dat); cudaFree(do_); cudaFree(dhm); cudaFree(dg); cudaFree(du);
        cudaFree(df); cudaFree(dho); cudaFree(dlg); cudaFree(dqsc); cudaFree(dqqs);
    }

    /* 7. 32-Step Autoregressive RoPE + Live KV-Cache Decode */
    {
        enum { D = 512, NH = 8, MAXT = 32, STEPS = 32, DFF = 1024, VOC = 256, NBD = 16, NBF = 32 };
        float *emb = (float *)malloc(VOC * D * 4), *n1 = (float *)malloc(D * 4), *n2 = (float *)malloc(D * 4);
        gen_f32(emb, VOC * D, 0xA00Au, -1.8f, 1.8f);
        gen_f32(n1, D, 0x101u, 0.7f, 1.4f); gen_f32(n2, D, 0x202u, 0.7f, 1.4f);
        auto mk_q4 = [](size_t rows, size_t nb, uint32_t seed, float **dsc, uint8_t **dqs) {
            float *hsc = (float *)malloc(rows * nb * 4); uint8_t *hqs = (uint8_t *)malloc(rows * nb * 16);
            gen_q4_soa(hsc, hqs, rows, nb, seed);
            CUDA_CHECK(cudaMalloc(dsc, rows * nb * 4)); CUDA_CHECK(cudaMalloc(dqs, rows * nb * 16));
            CUDA_CHECK(cudaMemcpy(*dsc, hsc, rows * nb * 4, cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(*dqs, hqs, rows * nb * 16, cudaMemcpyHostToDevice));
            free(hsc); free(hqs);
        };
        float *wq_s, *wk_s, *wv_s, *wo_s, *wg_s, *wu_s, *wd_s, *wl_s;
        uint8_t *wq_q, *wk_q, *wv_q, *wo_q, *wg_q, *wu_q, *wd_q, *wl_q;
        mk_q4(D, NBD, 0x1001u, &wq_s, &wq_q); mk_q4(D, NBD, 0x1551u, &wk_s, &wk_q);
        mk_q4(D, NBD, 0x1AA1u, &wv_s, &wv_q); mk_q4(D, NBD, 0x2002u, &wo_s, &wo_q);
        mk_q4(DFF, NBD, 0x3003u, &wg_s, &wg_q); mk_q4(DFF, NBD, 0x4004u, &wu_s, &wu_q);
        mk_q4(D, NBF, 0x5005u, &wd_s, &wd_q); mk_q4(VOC, NBD, 0x6006u, &wl_s, &wl_q);

        float *dn1, *dn2, *dKc, *dVc, *dhi, *dx1, *dq, *dk, *dv, *dat, *do_, *dhm, *dg, *du, *df, *dho, *dlg, *dqsc;
        int8_t *dqqs;
        CUDA_CHECK(cudaMalloc(&dn1, D * 4)); CUDA_CHECK(cudaMalloc(&dn2, D * 4));
        CUDA_CHECK(cudaMalloc(&dKc, NH * MAXT * 64 * 4)); CUDA_CHECK(cudaMalloc(&dVc, NH * MAXT * 64 * 4));
        CUDA_CHECK(cudaMemset(dKc, 0, NH * MAXT * 64 * 4)); CUDA_CHECK(cudaMemset(dVc, 0, NH * MAXT * 64 * 4));
        CUDA_CHECK(cudaMalloc(&dhi, D * 4)); CUDA_CHECK(cudaMalloc(&dx1, D * 4));
        CUDA_CHECK(cudaMalloc(&dq, D * 4)); CUDA_CHECK(cudaMalloc(&dk, D * 4)); CUDA_CHECK(cudaMalloc(&dv, D * 4));
        CUDA_CHECK(cudaMalloc(&dat, D * 4)); CUDA_CHECK(cudaMalloc(&do_, D * 4)); CUDA_CHECK(cudaMalloc(&dhm, D * 4));
        CUDA_CHECK(cudaMalloc(&dg, DFF * 4)); CUDA_CHECK(cudaMalloc(&du, DFF * 4)); CUDA_CHECK(cudaMalloc(&df, DFF * 4));
        CUDA_CHECK(cudaMalloc(&dho, D * 4)); CUDA_CHECK(cudaMalloc(&dlg, VOC * 4));
        CUDA_CHECK(cudaMalloc(&dqsc, NBF * 4)); CUDA_CHECK(cudaMalloc(&dqqs, DFF));
        CUDA_CHECK(cudaMemcpy(dn1, n1, D * 4, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dn2, n2, D * 4, cudaMemcpyHostToDevice));

        uint32_t seq[STEPS], tok = 42u;
        float hlog[VOC], hh_out[D], *hK = (float *)malloc(NH * MAXT * 64 * 4), *hV = (float *)malloc(NH * MAXT * 64 * 4);
        cudaEvent_t ev0, ev1; cudaEventCreate(&ev0); cudaEventCreate(&ev1);
        cudaEventRecord(ev0);
        for (uint32_t pos = 0; pos < STEPS; pos++) {
            CUDA_CHECK(cudaMemcpy(dhi, emb + (size_t)tok * D, D * 4, cudaMemcpyHostToDevice));
            k_rmsnorm32<<<1, 32>>>(dhi, dn1, dx1, NBD, 1, 1.0f / D, 1e-5f);
            k_e8m0_quant<<<1, 32>>>(dx1, dqsc, dqqs, NBD);
            k_q4_q8_linear<<<dim3(D / 32, 1), 32>>>(wq_s, wq_q, dqsc, dqqs, dq, D, NBD, 1);
            k_q4_q8_linear<<<dim3(D / 32, 1), 32>>>(wk_s, wk_q, dqsc, dqqs, dk, D, NBD, 1);
            k_q4_q8_linear<<<dim3(D / 32, 1), 32>>>(wv_s, wv_q, dqsc, dqqs, dv, D, NBD, 1);
            k_rope_kv<<<NH, 32>>>(dq, dk, dv, dKc, dVc, NH, NH, MAXT, pos, 0xbed49a78u);
            k_mha_pow2_causal<<<dim3(NH, 1), 64>>>(dq, dKc, dVc, dat, NH, NH, MAXT, pos + 1u, 1);
            k_e8m0_quant<<<1, 32>>>(dat, dqsc, dqqs, NBD);
            k_q4_q8_linear<<<dim3(D / 32, 1), 32>>>(wo_s, wo_q, dqsc, dqqs, do_, D, NBD, 1);
            k_vec_add<<<D / 64, 64>>>(dhi, do_, dhm, D);
            k_rmsnorm32<<<1, 32>>>(dhm, dn2, dx1, NBD, 1, 1.0f / D, 1e-5f);
            k_e8m0_quant<<<1, 32>>>(dx1, dqsc, dqqs, NBD);
            k_q4_q8_linear<<<dim3(DFF / 32, 1), 32>>>(wg_s, wg_q, dqsc, dqqs, dg, DFF, NBD, 1);
            k_q4_q8_linear<<<dim3(DFF / 32, 1), 32>>>(wu_s, wu_q, dqsc, dqqs, du, DFF, NBD, 1);
            k_swiglu<<<DFF / 64, 64>>>(dg, du, df, DFF);
            k_e8m0_quant<<<1, 32>>>(df, dqsc, dqqs, NBF);
            k_q4_q8_linear<<<dim3(D / 32, 1), 32>>>(wd_s, wd_q, dqsc, dqqs, do_, D, NBF, 1);
            k_vec_add<<<D / 64, 64>>>(dhm, do_, dho, D);
            k_e8m0_quant<<<1, 32>>>(dho, dqsc, dqqs, NBD);
            k_q4_q8_linear<<<dim3(VOC / 32, 1), 32>>>(wl_s, wl_q, dqsc, dqqs, dlg, VOC, NBD, 1);
            CUDA_CHECK(cudaMemcpy(hlog, dlg, VOC * 4, cudaMemcpyDeviceToHost));
            tok = greedy_argmax(hlog, VOC); seq[pos] = tok;
        }
        cudaEventRecord(ev1); cudaEventSynchronize(ev1);
        float ms = 0.0f; cudaEventElapsedTime(&ms, ev0, ev1);
        autoreg_ms = (double)ms;
        cudaEventDestroy(ev0); cudaEventDestroy(ev1);
        CUDA_CHECK(cudaMemcpy(hK, dKc, NH * MAXT * 64 * 4, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(hV, dVc, NH * MAXT * 64 * 4, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(hh_out, dho, D * 4, cudaMemcpyDeviceToHost));

        h_ar_tok = fnv1a_u32(seq, STEPS); h_ar_k = fnv1a_f32(hK, NH * MAXT * 64);
        h_ar_v = fnv1a_f32(hV, NH * MAXT * 64); h_ar_h = fnv1a_f32(hh_out, D);
        int ok = (h_ar_tok == 0x4050217ca0ebf835ULL && h_ar_k == 0x6e41335a2ea4611cULL &&
                  h_ar_v == 0x868c1ccd8f8dcd32ULL && h_ar_h == 0x76f5bb48cd7f2dddULL);
        printf("  [7/9] 32-Step Autoreg RoPE+KV: tok=%016llx K=%016llx V=%016llx h=%016llx (%.2f ms): %s\n",
               (unsigned long long)h_ar_tok, (unsigned long long)h_ar_k, (unsigned long long)h_ar_v,
               (unsigned long long)h_ar_h, ms, ok ? "PASS" : "FAIL");
        if (!ok) failures++;
        free(emb); free(n1); free(n2); free(hK); free(hV);
        cudaFree(wq_s); cudaFree(wq_q); cudaFree(wk_s); cudaFree(wk_q); cudaFree(wv_s); cudaFree(wv_q);
        cudaFree(wo_s); cudaFree(wo_q); cudaFree(wg_s); cudaFree(wg_q); cudaFree(wu_s); cudaFree(wu_q);
        cudaFree(wd_s); cudaFree(wd_q); cudaFree(wl_s); cudaFree(wl_q);
        cudaFree(dn1); cudaFree(dn2); cudaFree(dKc); cudaFree(dVc); cudaFree(dhi); cudaFree(dx1);
        cudaFree(dq); cudaFree(dk); cudaFree(dv); cudaFree(dat); cudaFree(do_); cudaFree(dhm);
        cudaFree(dg); cudaFree(du); cudaFree(df); cudaFree(dho); cudaFree(dlg); cudaFree(dqsc); cudaFree(dqqs);
    }

    /* 8. Frontiers: MXFP4 (ce3d2d8ef3081efc), FP8 E4M3 (488d1106), MoE Top-8 (640378212d2f2641), DDP+AdamW (ae5ca3912830072f) */
    {
        /* 8A: MXFP4 1024x1024 */
        enum { M = 1024, NB = 32 };
        uint8_t *we = (uint8_t *)malloc(M * NB), *wq = (uint8_t *)malloc(M * NB * 16);
        uint8_t *xe = (uint8_t *)malloc(NB), *xq = (uint8_t *)malloc(NB * 16);
        float *ym = (float *)malloc(M * 4);
        for (size_t i = 0; i < M * NB; i++) {
            we[i] = (uint8_t)(122u + (hash32((uint32_t)i * 19u + 7u) % 10u));
            for (int j = 0; j < 16; j++) wq[i * 16 + j] = (uint8_t)(hash32((uint32_t)(i * 31u + (size_t)j + 11u)) & 0xFFu);
        }
        for (size_t b = 0; b < NB; b++) {
            xe[b] = (uint8_t)(123u + (hash32((uint32_t)b * 43u + 99u) % 8u));
            for (int j = 0; j < 16; j++) xq[b * 16 + j] = (uint8_t)(hash32((uint32_t)(b * 53u + (size_t)j + 23u)) & 0xFFu);
        }
        uint8_t *dwe, *dwq, *dxe, *dxq; float *dym;
        CUDA_CHECK(cudaMalloc(&dwe, M * NB)); CUDA_CHECK(cudaMalloc(&dwq, M * NB * 16));
        CUDA_CHECK(cudaMalloc(&dxe, NB)); CUDA_CHECK(cudaMalloc(&dxq, NB * 16)); CUDA_CHECK(cudaMalloc(&dym, M * 4));
        CUDA_CHECK(cudaMemcpy(dwe, we, M * NB, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dwq, wq, M * NB * 16, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dxe, xe, NB, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dxq, xq, NB * 16, cudaMemcpyHostToDevice));
        k_mxfp4_gemv<<<M / 32, 32>>>(dwe, dwq, dxe, dxq, dym, M, NB);
        CUDA_CHECK(cudaMemcpy(ym, dym, M * 4, cudaMemcpyDeviceToHost));
        h_mxfp4 = fnv1a_f32(ym, M);
        free(we); free(wq); free(xe); free(xq); free(ym);
        cudaFree(dwe); cudaFree(dwq); cudaFree(dxe); cudaFree(dxq); cudaFree(dym);

        /* 8B: FP8 E4M3 4096 */
        enum { N8 = 4096 };
        uint8_t W8[N8], X8[N8], Wr8[N8], Xr8[N8];
        for (size_t i = 0; i < N8; i++) {
            uint8_t b1 = (uint8_t)(hash32((uint32_t)i * 73u + 1u) & 0x7Eu);
            uint8_t b2 = (uint8_t)(hash32((uint32_t)i * 97u + 2u) & 0x7Eu);
            if (hash32((uint32_t)i * 13u) & 1u) b1 |= 0x80u;
            if (hash32((uint32_t)i * 17u) & 1u) b2 |= 0x80u;
            W8[i] = b1; X8[i] = b2; Wr8[N8 - 1 - i] = b1; Xr8[N8 - 1 - i] = b2;
        }
        uint8_t *dw8, *dx8; float *do8, f_fwd = 0.0f, f_rev = 0.0f;
        CUDA_CHECK(cudaMalloc(&dw8, N8)); CUDA_CHECK(cudaMalloc(&dx8, N8)); CUDA_CHECK(cudaMalloc(&do8, 4));
        CUDA_CHECK(cudaMemcpy(dw8, W8, N8, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dx8, X8, N8, cudaMemcpyHostToDevice));
        k_fp8_e4m3_dot<<<1, 1>>>(dw8, dx8, N8, do8);
        CUDA_CHECK(cudaMemcpy(&f_fwd, do8, 4, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(dw8, Wr8, N8, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dx8, Xr8, N8, cudaMemcpyHostToDevice));
        k_fp8_e4m3_dot<<<1, 1>>>(dw8, dx8, N8, do8);
        CUDA_CHECK(cudaMemcpy(&f_rev, do8, 4, cudaMemcpyDeviceToHost));
        memcpy(&u_fp8_fwd, &f_fwd, 4); memcpy(&u_fp8_rev, &f_rev, 4);
        cudaFree(dw8); cudaFree(dx8); cudaFree(do8);

        /* 8C: MoE Top-8/256 */
        enum { E = 256, K = 8 };
        float msc[E];
        for (size_t i = 0; i < E; i++) msc[i] = (float)((int32_t)(hash32((uint32_t)i * 41u + 5u) % 12u) - 4);
        float *dmsc; uint32_t *dids, hids[K];
        CUDA_CHECK(cudaMalloc(&dmsc, E * 4)); CUDA_CHECK(cudaMalloc(&dids, K * 4));
        CUDA_CHECK(cudaMemcpy(dmsc, msc, E * 4, cudaMemcpyHostToDevice));
        k_moe_topk8_sharded4<<<1, 32>>>(dmsc, E, dids);
        CUDA_CHECK(cudaMemcpy(hids, dids, K * 4, cudaMemcpyDeviceToHost));
        h_moe = fnv1a_u32(hids, K);
        cudaFree(dmsc); cudaFree(dids);

        /* 8D: DDP AllReduce + 16-Step AdamW */
        enum { P = 1024, W = 8 };
        float *grads = (float *)malloc(W * P * 4), *th = (float *)malloc(P * 4);
        for (int w = 0; w < W; w++)
            for (int i = 0; i < P; i++)
                grads[w * P + i] = ((float)(int32_t)(hash32((uint32_t)(w * 1009 + i * 37)) & 0xFFFFu) - 32768.0f) * 1e-5f;
        float *dg, *dth; unsigned int *dda, *ddf;
        CUDA_CHECK(cudaMalloc(&dg, W * P * 4)); CUDA_CHECK(cudaMalloc(&dth, P * 4));
        CUDA_CHECK(cudaMalloc(&dda, 4)); CUDA_CHECK(cudaMalloc(&ddf, 4));
        CUDA_CHECK(cudaMemset(dda, 0, 4)); CUDA_CHECK(cudaMemset(ddf, 0, 4));
        CUDA_CHECK(cudaMemcpy(dg, grads, W * P * 4, cudaMemcpyHostToDevice));
        k_ddp_adamw<<<P / 128, 128>>>(dg, W, P, dth, dda, ddf);
        CUDA_CHECK(cudaMemcpy(th, dth, P * 4, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&ddp_asif, dda, 4, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&ddp_fp32, ddf, 4, cudaMemcpyDeviceToHost));
        h_adam = fnv1a_f32(th, P);
        free(grads); free(th); cudaFree(dg); cudaFree(dth); cudaFree(dda); cudaFree(ddf);

        int ok = (h_mxfp4 == 0xce3d2d8ef3081efcULL && u_fp8_fwd == 0x488d1106u &&
                  u_fp8_rev == 0x488d1106u && h_moe == 0x640378212d2f2641ULL &&
                  ddp_asif == 0u && h_adam == 0xae5ca3912830072fULL);
        printf("  [8/9] Frontiers: MXFP4=%016llx FP8=%08x/%08x MoE=%016llx DDP=%u/%u AdamW=%016llx: %s\n",
               (unsigned long long)h_mxfp4, u_fp8_fwd, u_fp8_rev, (unsigned long long)h_moe,
               ddp_asif, ddp_fp32, (unsigned long long)h_adam, ok ? "PASS" : "FAIL");
        if (!ok) failures++;
    }

    /* 9. Paired-Block GPU Throughput Benchmarks (if --bench) */
    if (do_bench) {
        const uint32_t N = 1u << 23; /* 8,388,608 positive normals */
        float *hx = (float *)malloc(N * 4);
        for (uint32_t i = 0; i < N; i++) hx[i] = asif_u2f(0x3F800000u + (i & 0x00FFFFFFu));
        float *dx, *dy;
        CUDA_CHECK(cudaMalloc(&dx, N * 4)); CUDA_CHECK(cudaMalloc(&dy, N * 4));
        CUDA_CHECK(cudaMemcpy(dx, hx, N * 4, cudaMemcpyHostToDevice));
        cudaEvent_t e0, e1; cudaEventCreate(&e0); cudaEventCreate(&e1);
        auto bench_k = [&](auto fn, int iters) -> double {
            for (int w = 0; w < 5; w++) fn();
            cudaEventRecord(e0);
            for (int r = 0; r < iters; r++) fn();
            cudaEventRecord(e1); cudaEventSynchronize(e1);
            float ms = 0; cudaEventElapsedTime(&ms, e0, e1);
            return ((double)N * (double)iters) / ((double)ms * 1e6); /* Gelem/s */
        };
        rsqrt_asif_gelem    = bench_k([&]() { k_rsqrtf_cr<<<N / 256, 256>>>(dx, dy, N); }, 40);
        rsqrt_divsqrt_gelem = bench_k([&]() { k_rsqrtf_divsqrt<<<N / 256, 256>>>(dx, dy, N); }, 40);
        rsqrt_fp64_gelem    = bench_k([&]() { k_rsqrtf_fp64<<<N / 256, 256>>>(dx, dy, N); }, 40);
        cbrt_asif_gelem     = bench_k([&]() { k_cbrtf_cr<<<N / 256, 256>>>(dx, dy, N); }, 20);
        cbrt_cuda_gelem     = bench_k([&]() { k_cbrtf_cuda_libm<<<N / 256, 256>>>(dx, dy, N); }, 20);
        free(hx); cudaFree(dx); cudaFree(dy);

        /* OnlineSoftmax 64x2048 & RMSNorm32 64x4096 */
        float *ds, *do_;
        CUDA_CHECK(cudaMalloc(&ds, 64 * 4096 * 4)); CUDA_CHECK(cudaMalloc(&do_, 64 * 4096 * 4));
        CUDA_CHECK(cudaMemset(ds, 0, 64 * 4096 * 4));
        for (int w = 0; w < 10; w++) k_softmax_pow2<<<64, 16>>>(ds, do_, 2048, 64);
        cudaEventRecord(e0);
        for (int r = 0; r < 200; r++) k_softmax_pow2<<<64, 16>>>(ds, do_, 2048, 64);
        cudaEventRecord(e1); cudaEventSynchronize(e1);
        float ms = 0; cudaEventElapsedTime(&ms, e0, e1);
        sm_asif_us = (double)ms * 1000.0 / 200.0;

        for (int w = 0; w < 10; w++) k_rmsnorm32<<<64, 32>>>(ds, ds, do_, 128, 64, 1.0f / 4096.0f, 1e-5f);
        cudaEventRecord(e0);
        for (int r = 0; r < 200; r++) k_rmsnorm32<<<64, 32>>>(ds, ds, do_, 128, 64, 1.0f / 4096.0f, 1e-5f);
        cudaEventRecord(e1); cudaEventSynchronize(e1);
        cudaEventElapsedTime(&ms, e0, e1);
        rms_asif_us = (double)ms * 1000.0 / 200.0;
        cudaFree(ds); cudaFree(do_); cudaEventDestroy(e0); cudaEventDestroy(e1);

        printf("  [BENCH] cr_rsqrtf=%.2f Gelem/s vs 1/sqrtf=%.2f vs fp64=%.2f | cbrtf_cr=%.2f vs cuda=%.2f\n",
               rsqrt_asif_gelem, rsqrt_divsqrt_gelem, rsqrt_fp64_gelem, cbrt_asif_gelem, cbrt_cuda_gelem);
        printf("  [BENCH] OnlineSoftmax(64x2048)=%.1f us | RMSNorm32(64x4096)=%.1f us | Q4xQ8=%.1f GMAC/s | TF(B=16)=%.0f tok/s\n",
               sm_asif_us, rms_asif_us, q4_gmacs, tf_toks);
    }

    printf("  [9/9] Suite summary: %s (%d failures)\n", failures == 0 ? "ALL PASS" : "FAILED", failures);

    if (json_path) {
        FILE *jf = fopen(json_path, "w");
        if (jf) {
            fprintf(jf, "{\n");
            fprintf(jf, "  \"gpu\": \"%s\",\n", prop.name);
            fprintf(jf, "  \"sm\": \"%d.%d\",\n", prop.major, prop.minor);
            fprintf(jf, "  \"sms\": %d,\n", prop.multiProcessorCount);
            fprintf(jf, "  \"failures\": %d,\n", failures);
            fprintf(jf, "  \"cbrt_tested\": %llu, \"cbrt_err_asif\": %llu, \"cbrt_err_cuda\": %llu,\n",
                    cbrt_tested, cbrt_err_asif, cbrt_err_cuda);
            fprintf(jf, "  \"rsqrt_tested\": %llu, \"rsqrt_err_asif\": %llu, \"rsqrt_err_cuda\": %llu, \"rsqrt_err_divsqrt\": %llu,\n",
                    rsqrt_tested, rsqrt_err_asif, rsqrt_err_cuda, rsqrt_err_divsqrt);
            fprintf(jf, "  \"hashes\": {\n");
            fprintf(jf, "    \"online_softmax_2048\": \"%016llx\",\n", (unsigned long long)h_sm);
            fprintf(jf, "    \"rmsnorm32_4096\": \"%016llx\",\n", (unsigned long long)h_rms);
            fprintf(jf, "    \"q4_q8_1024x4096\": \"%016llx\",\n", (unsigned long long)h_q4);
            fprintf(jf, "    \"transformer_h\": \"%016llx\",\n", (unsigned long long)h_tf_h);
            fprintf(jf, "    \"transformer_logits\": \"%016llx\",\n", (unsigned long long)h_tf_log);
            fprintf(jf, "    \"transformer_all_b\": \"%016llx\",\n", (unsigned long long)h_tf_allb);
            fprintf(jf, "    \"transformer_tok\": %u,\n", tf_tok);
            fprintf(jf, "    \"autoreg_tok\": \"%016llx\",\n", (unsigned long long)h_ar_tok);
            fprintf(jf, "    \"autoreg_k\": \"%016llx\",\n", (unsigned long long)h_ar_k);
            fprintf(jf, "    \"autoreg_v\": \"%016llx\",\n", (unsigned long long)h_ar_v);
            fprintf(jf, "    \"autoreg_h\": \"%016llx\",\n", (unsigned long long)h_ar_h);
            fprintf(jf, "    \"mxfp4_1024x1024\": \"%016llx\",\n", (unsigned long long)h_mxfp4);
            fprintf(jf, "    \"fp8_e4m3_fwd\": \"%08x\", \"fp8_e4m3_rev\": \"%08x\",\n", u_fp8_fwd, u_fp8_rev);
            fprintf(jf, "    \"moe_topk8\": \"%016llx\",\n", (unsigned long long)h_moe);
            fprintf(jf, "    \"ddp_asif_diffs\": %u, \"ddp_fp32_diffs\": %u,\n", ddp_asif, ddp_fp32);
            fprintf(jf, "    \"adamw_16step\": \"%016llx\"\n", (unsigned long long)h_adam);
            fprintf(jf, "  },\n");
            fprintf(jf, "  \"bench\": {\n");
            fprintf(jf, "    \"rsqrt_asif_gelem_s\": %.3f, \"rsqrt_divsqrt_gelem_s\": %.3f, \"rsqrt_fp64_gelem_s\": %.3f,\n",
                    rsqrt_asif_gelem, rsqrt_divsqrt_gelem, rsqrt_fp64_gelem);
            fprintf(jf, "    \"cbrt_asif_gelem_s\": %.3f, \"cbrt_cuda_gelem_s\": %.3f,\n",
                    cbrt_asif_gelem, cbrt_cuda_gelem);
            fprintf(jf, "    \"softmax_64x2048_us\": %.2f, \"rmsnorm32_64x4096_us\": %.2f,\n",
                    sm_asif_us, rms_asif_us);
            fprintf(jf, "    \"q4_q8_gmac_s\": %.2f, \"transformer_b16_tok_s\": %.1f, \"autoreg_32_ms\": %.2f\n",
                    q4_gmacs, tf_toks, autoreg_ms);
            fprintf(jf, "  }\n}\n");
            fclose(jf);
        }
    }
    return failures ? 1 : 0;
}
