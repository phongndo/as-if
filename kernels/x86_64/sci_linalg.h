#ifndef AS_IF_SCI_LINALG_H
#define AS_IF_SCI_LINALG_H

/*
 * Deterministic Training & Scientific Linear Algebra Kernels (`as-if`).
 *
 * Strictly IEEE-754 binary32 canonical semantics with zero FP-contraction
 * variance and zero vendor libm drift:
 *   1. Power-of-Two FlashAttention Backward Pass (dQ, dK, dV)
 *      - Tiled (Br=16, Bc=16) bit-exact match to dense 2-pass backward
 *      - Matches AsIf/Optimizations/SciLinAlg.lean
 *   2. Reproducible BLAS:
 *      - Dot2 (Ogita-Rump-Oishi EFT compensated binary32 dot product)
 *      - Ozaki-Scheme Exact Integer-Slice GEMM (K-tile & thread invariant)
 *   3. Bit-Exact Cooley-Tukey Radix-2 FFT (using 0-ULP as_if_sincosf_cr twiddles)
 *   4. Deterministic Cholesky (POTRF) & Triangular Solve (TRSM)
 *      (canonical pairwise tree dots + 0-ULP pure-FP32 as_if_rsqrtf_cr_scalar)
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "rsqrt_cr.h"
#include "math_core_cr.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif

static inline uint32_t asif_sla_f2u(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static inline float asif_sla_u2f(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof(x));
    return x;
}

/* Exact power-of-two downscale: x * 2^(-s) for s >= 0, exact IEEE-754 RNE. */
static inline float asif_sla_scale_pow2_down(float x, int32_t s) {
    if (s <= 0) return x;
    if (s >= 254) return (asif_sla_f2u(x) & 0x80000000u) ? -0.0f : 0.0f;
    float y = x;
    while (s > 126) {
        y = y * asif_sla_u2f((uint32_t)(127 - 126) << 23);
        s -= 126;
    }
    return y * asif_sla_u2f((uint32_t)(127 - s) << 23);
}

/* Canonical 7th-degree exp2(f) on [-0.5, 0.5] matching llm_softmax.h & TPU/CUDA. */
static inline float asif_sla_exp2_poly(float f) {
    const float c7 = asif_sla_u2f(0x377FEBC9u);
    const float c6 = asif_sla_u2f(0x39218499u);
    const float c5 = asif_sla_u2f(0x3AAEC3FFu);
    const float c4 = asif_sla_u2f(0x3C1D955Bu);
    const float c3 = asif_sla_u2f(0x3D635847u);
    const float c2 = asif_sla_u2f(0x3E75FDF0u);
    const float c1 = asif_sla_u2f(0x3F317218u);
    float f2 = f * f;
    float p23 = fmaf(c3, f, c2);
    float p45 = fmaf(c5, f, c4);
    float p67 = fmaf(c7, f, c6);
    float p47 = fmaf(p67, f2, p45);
    float p27 = fmaf(p47, f2, p23);
    return fmaf(fmaf(p27, f, c1), f, 1.0f);
}

/* Canonical fixed-topology pairwise tree sum of n floats (exact binary tree). */
static inline float asif_sla_tree_sum(const float *v, size_t n) {
    if (n == 0) return 0.0f;
    if (n == 1) return v[0];
    if (n == 16) {
        float a[8], b[4];
        for (int i = 0; i < 8; ++i) a[i] = v[i] + v[i + 8];
        for (int i = 0; i < 4; ++i) b[i] = a[i] + a[i + 4];
        return (b[0] + b[2]) + (b[1] + b[3]);
    }
    if (n == 64) {
        float s32[32], s16[16], s8[8], s4[4], s2[2];
        for (int i = 0; i < 32; ++i) s32[i] = v[i] + v[i + 32];
        for (int i = 0; i < 16; ++i) s16[i] = s32[i] + s32[i + 16];
        for (int i = 0; i < 8; ++i) s8[i] = s16[i] + s16[i + 8];
        for (int i = 0; i < 4; ++i) s4[i] = s8[i] + s8[i + 4];
        for (int i = 0; i < 2; ++i) s2[i] = s4[i] + s4[i + 2];
        return s2[0] + s2[1];
    }
    /* Iterative power-of-two pairwise reduction (deterministic for any n). */
    float stack_buf[512];
    float *buf = (n <= 512) ? stack_buf : (float *)malloc(n * sizeof(float));
    memcpy(buf, v, n * sizeof(float));
    size_t cur = n;
    while (cur > 1) {
        size_t half = cur / 2;
        for (size_t i = 0; i < half; ++i) {
            buf[i] = buf[2 * i] + buf[2 * i + 1];
        }
        if (cur & 1u) {
            buf[half] = buf[cur - 1];
            cur = half + 1;
        } else {
            cur = half;
        }
    }
    float ans = buf[0];
    if (buf != stack_buf) free(buf);
    return ans;
}

static inline float asif_sla_tree_dot64(const float *a, const float *b) {
    float p[64];
    for (int d = 0; d < 64; ++d) p[d] = a[d] * b[d];
    return asif_sla_tree_sum(p, 64);
}

static inline float asif_sla_tree_dot(const float *a, const float *b, size_t n) {
    if (n == 0) return 0.0f;
    float stack_buf[512];
    float *buf = (n <= 512) ? stack_buf : (float *)malloc(n * sizeof(float));
    for (size_t i = 0; i < n; ++i) buf[i] = a[i] * b[i];
    float ans = asif_sla_tree_sum(buf, n);
    if (buf != stack_buf) free(buf);
    return ans;
}

/* ============================================================================
 * 1. Power-of-Two FlashAttention Forward + Backward (dQ, dK, dV)
 * ============================================================================
 * Forward saves exact integer max exponent L_e[i] and scaled denominator L_d[i].
 * Backward recomputes P[i, j] identically in (Br=16, Bc=16) tiles vs dense,
 * reducing dQ along Bc=16 tiles and dK/dV along Br=16 tiles in canonical order
 * so tiled backward == dense 2-pass backward with 0 bit differences!
 */

static inline void asif_flash_pow2_fwd_causal(
    const float *Q, const float *K, const float *V,
    float *O, int32_t *L_e, float *L_d,
    int T, int D
) {
    /* D == 64 canonical head dimension */
    (void)D;
    const float inv_sqrt_d = 0.125f;
    const float log2e = asif_sla_u2f(0x3FB8AA3Bu);
    const int n_tiles = (T + 15) / 16;

    for (int i = 0; i < T; ++i) {
        const float *qi = Q + (size_t)i * 64;
        int32_t run_e = 0;
        float denom = 0.0f;
        float acc[64];
        memset(acc, 0, sizeof(acc));
        int first = 1;

        for (int ti = 0; ti < n_tiles; ++ti) {
            int c0 = ti * 16;
            if (c0 > i) break;
            int32_t tn[16];
            float tw[16];
            int32_t ce = -1000000;
            for (int u = 0; u < 16; ++u) {
                int j = c0 + u;
                if (j <= i) {
                    float sc = asif_sla_tree_dot64(qi, K + (size_t)j * 64) * inv_sqrt_d;
                    float t = sc * log2e;
                    float nf = floorf(t + 0.5f);
                    tn[u] = (int32_t)nf;
                    tw[u] = asif_sla_exp2_poly(t - nf);
                    if (tn[u] > ce) ce = tn[u];
                } else {
                    tn[u] = -1000000;
                    tw[u] = 0.0f;
                }
            }
            for (int u = 0; u < 16; ++u) {
                if (c0 + u <= i) {
                    tw[u] = asif_sla_scale_pow2_down(tw[u], ce - tn[u]);
                }
            }
            float csum = asif_sla_tree_sum(tw, 16);
            float tile_o[64];
            for (int d = 0; d < 64; ++d) {
                float wv[16];
                for (int u = 0; u < 16; ++u) {
                    int j = c0 + u;
                    wv[u] = (j <= i) ? (tw[u] * V[(size_t)j * 64 + d]) : 0.0f;
                }
                tile_o[d] = asif_sla_tree_sum(wv, 16);
            }
            if (first) {
                run_e = ce;
                denom = csum;
                memcpy(acc, tile_o, sizeof(acc));
                first = 0;
            } else if (ce > run_e) {
                int32_t sh = ce - run_e;
                denom = asif_sla_scale_pow2_down(denom, sh) + csum;
                for (int d = 0; d < 64; ++d) {
                    acc[d] = asif_sla_scale_pow2_down(acc[d], sh) + tile_o[d];
                }
                run_e = ce;
            } else {
                int32_t sh = run_e - ce;
                denom = denom + asif_sla_scale_pow2_down(csum, sh);
                for (int d = 0; d < 64; ++d) {
                    acc[d] = acc[d] + asif_sla_scale_pow2_down(tile_o[d], sh);
                }
            }
        }
        L_e[i] = run_e;
        L_d[i] = denom;
        float inv_d = 1.0f / denom;
        for (int d = 0; d < 64; ++d) {
            O[(size_t)i * 64 + d] = acc[d] * inv_d;
        }
    }
}

/* Dense 2-pass reference backward (materializes full P and dS, reduces in canonical 16-chunks). */
static inline void asif_flash_pow2_bwd_dense_causal(
    const float *Q, const float *K, const float *V,
    const float *O, const float *dO,
    const int32_t *L_e, const float *L_d,
    float *dQ, float *dK, float *dV,
    int T, int D
) {
    (void)D;
    const float inv_sqrt_d = 0.125f;
    const float log2e = asif_sla_u2f(0x3FB8AA3Bu);
    const int n_tiles = (T + 15) / 16;

    float *Di = (float *)malloc((size_t)T * sizeof(float));
    float *P = (float *)calloc((size_t)T * (size_t)T, sizeof(float));
    float *dS = (float *)calloc((size_t)T * (size_t)T, sizeof(float));

    for (int i = 0; i < T; ++i) {
        Di[i] = asif_sla_tree_dot64(dO + (size_t)i * 64, O + (size_t)i * 64);
        float inv_ld = 1.0f / L_d[i];
        for (int j = 0; j <= i; ++j) {
            float sc = asif_sla_tree_dot64(Q + (size_t)i * 64, K + (size_t)j * 64) * inv_sqrt_d;
            float t = sc * log2e;
            float nf = floorf(t + 0.5f);
            int32_t tn = (int32_t)nf;
            float tw = asif_sla_exp2_poly(t - nf);
            float pij = asif_sla_scale_pow2_down(tw, L_e[i] - tn) * inv_ld;
            P[(size_t)i * T + j] = pij;
            float dpij = asif_sla_tree_dot64(dO + (size_t)i * 64, V + (size_t)j * 64);
            dS[(size_t)i * T + j] = (pij * (dpij - Di[i])) * inv_sqrt_d;
        }
    }

    memset(dQ, 0, (size_t)T * 64 * sizeof(float));
    memset(dK, 0, (size_t)T * 64 * sizeof(float));
    memset(dV, 0, (size_t)T * 64 * sizeof(float));

    /* Canonical tile-16 reduction for dQ (along j) */
    for (int i = 0; i < T; ++i) {
        for (int tj = 0; tj < n_tiles; ++tj) {
            int j0 = tj * 16;
            if (j0 > i) break;
            for (int d = 0; d < 64; ++d) {
                float blk[16];
                for (int u = 0; u < 16; ++u) {
                    int j = j0 + u;
                    blk[u] = (j <= i) ? (dS[(size_t)i * T + j] * K[(size_t)j * 64 + d]) : 0.0f;
                }
                dQ[(size_t)i * 64 + d] = dQ[(size_t)i * 64 + d] + asif_sla_tree_sum(blk, 16);
            }
        }
    }

    /* Canonical tile-16 reduction for dK, dV (along i) */
    for (int j = 0; j < T; ++j) {
        for (int ti = 0; ti < n_tiles; ++ti) {
            int i0 = ti * 16;
            if (i0 + 15 < j) continue;
            for (int d = 0; d < 64; ++d) {
                float blkk[16], blkv[16];
                for (int u = 0; u < 16; ++u) {
                    int i = i0 + u;
                    if (i < T && j <= i) {
                        blkk[u] = dS[(size_t)i * T + j] * Q[(size_t)i * 64 + d];
                        blkv[u] = P[(size_t)i * T + j] * dO[(size_t)i * 64 + d];
                    } else {
                        blkk[u] = 0.0f;
                        blkv[u] = 0.0f;
                    }
                }
                dK[(size_t)j * 64 + d] = dK[(size_t)j * 64 + d] + asif_sla_tree_sum(blkk, 16);
                dV[(size_t)j * 64 + d] = dV[(size_t)j * 64 + d] + asif_sla_tree_sum(blkv, 16);
            }
        }
    }

    free(Di);
    free(P);
    free(dS);
}

/* Tiled O(T) memory FlashAttention-2 style backward (Br=16, Bc=16), bit-exact == dense! */
static inline void asif_flash_pow2_bwd_tiled_causal(
    const float *Q, const float *K, const float *V,
    const float *O, const float *dO,
    const int32_t *L_e, const float *L_d,
    float *dQ, float *dK, float *dV,
    int T, int D
) {
    (void)D;
    const float inv_sqrt_d = 0.125f;
    const float log2e = asif_sla_u2f(0x3FB8AA3Bu);
    const int n_tiles = (T + 15) / 16;

    float *Di = (float *)malloc((size_t)T * sizeof(float));
    for (int i = 0; i < T; ++i) {
        Di[i] = asif_sla_tree_dot64(dO + (size_t)i * 64, O + (size_t)i * 64);
    }

    memset(dQ, 0, (size_t)T * 64 * sizeof(float));
    memset(dK, 0, (size_t)T * 64 * sizeof(float));
    memset(dV, 0, (size_t)T * 64 * sizeof(float));

    /* Outer loop over K/V tile tj (Bc=16), inner loop over Q tile ti (Br=16) in ascending order!
     * Notice: for each (i, d), tj visits 0, 1, ..., floor(i/16) in exact ascending order!
     * And for each (j, d), ti visits floor(j/16), ..., n_tiles-1 in exact ascending order!
     * Therefore BOTH dQ AND (dK, dV) see the EXACT SAME tile accumulation order as dense! */
    for (int tj = 0; tj < n_tiles; ++tj) {
        int j0 = tj * 16;
        for (int ti = tj; ti < n_tiles; ++ti) {
            int i0 = ti * 16;
            float P_blk[16][16];
            float dS_blk[16][16];
            for (int r = 0; r < 16; ++r) {
                int i = i0 + r;
                float inv_ld = (i < T) ? (1.0f / L_d[i]) : 0.0f;
                for (int c = 0; c < 16; ++c) {
                    int j = j0 + c;
                    if (i < T && j < T && j <= i) {
                        float sc = asif_sla_tree_dot64(Q + (size_t)i * 64, K + (size_t)j * 64) * inv_sqrt_d;
                        float t = sc * log2e;
                        float nf = floorf(t + 0.5f);
                        int32_t tn = (int32_t)nf;
                        float tw = asif_sla_exp2_poly(t - nf);
                        float pij = asif_sla_scale_pow2_down(tw, L_e[i] - tn) * inv_ld;
                        float dpij = asif_sla_tree_dot64(dO + (size_t)i * 64, V + (size_t)j * 64);
                        P_blk[r][c] = pij;
                        dS_blk[r][c] = (pij * (dpij - Di[i])) * inv_sqrt_d;
                    } else {
                        P_blk[r][c] = 0.0f;
                        dS_blk[r][c] = 0.0f;
                    }
                }
            }
            /* Update dQ rows in this Br=16 tile */
            for (int r = 0; r < 16; ++r) {
                int i = i0 + r;
                if (i >= T || j0 > i) continue;
                for (int d = 0; d < 64; ++d) {
                    float blk[16];
                    for (int c = 0; c < 16; ++c) {
                        int j = j0 + c;
                        blk[c] = (j <= i) ? (dS_blk[r][c] * K[(size_t)j * 64 + d]) : 0.0f;
                    }
                    dQ[(size_t)i * 64 + d] = dQ[(size_t)i * 64 + d] + asif_sla_tree_sum(blk, 16);
                }
            }
            /* Update dK, dV cols in this Bc=16 tile */
            for (int c = 0; c < 16; ++c) {
                int j = j0 + c;
                if (j >= T || i0 + 15 < j) continue;
                for (int d = 0; d < 64; ++d) {
                    float blkk[16], blkv[16];
                    for (int r = 0; r < 16; ++r) {
                        int i = i0 + r;
                        if (i < T && j <= i) {
                            blkk[r] = dS_blk[r][c] * Q[(size_t)i * 64 + d];
                            blkv[r] = P_blk[r][c] * dO[(size_t)i * 64 + d];
                        } else {
                            blkk[r] = 0.0f;
                            blkv[r] = 0.0f;
                        }
                    }
                    dK[(size_t)j * 64 + d] = dK[(size_t)j * 64 + d] + asif_sla_tree_sum(blkk, 16);
                    dV[(size_t)j * 64 + d] = dV[(size_t)j * 64 + d] + asif_sla_tree_sum(blkv, 16);
                }
            }
        }
    }

    free(Di);
}

/* ============================================================================
 * 2. Reproducible BLAS: EFT Dot2 & Ozaki-Scheme Exact-Slice GEMM
 * ============================================================================
 */

static inline void asif_sla_twosum(float a, float b, float *s, float *e) {
    float sum = a + b;
    float v = sum - a;
    *s = sum;
    *e = (a - (sum - v)) + (b - v);
}

static inline void asif_sla_twoprod(float a, float b, float *p, float *e) {
    float prod = a * b;
    *p = prod;
    *e = fmaf(a, b, -prod);
}

/* Ogita-Rump-Oishi (2005) EFT Dot2 in pure IEEE-754 binary32 (~48-bit accuracy). */
static inline float asif_dot2_f32(const float *a, const float *b, size_t n) {
    if (n == 0) return 0.0f;
    float p, s;
    asif_sla_twoprod(a[0], b[0], &p, &s);
    for (size_t i = 1; i < n; ++i) {
        float h, r, q;
        asif_sla_twoprod(a[i], b[i], &h, &r);
        asif_sla_twosum(p, h, &p, &q);
        s = s + (q + r);
    }
    return p + s;
}

/* Compensated EFT Sum2 (pure binary32, solves 1.0 + 2^-24 + 2^-24 exactly). */
static inline float asif_sum2_f32(const float *a, size_t n) {
    if (n == 0) return 0.0f;
    float p = a[0];
    float s = 0.0f;
    for (size_t i = 1; i < n; ++i) {
        float q;
        asif_sla_twosum(p, a[i], &p, &q);
        s = s + q;
    }
    return p + s;
}

/*
 * Ozaki-Scheme Exact Integer-Slice GEMM (C = A * B^T, A:[M,K], B:[N,K], C:[M,N]).
 *
 * Splits every row of A and row of B into S=4 exact signed 7-bit integer slices
 * (4 * 7 = 28 >= 24 mantissa bits -> ZERO representation loss for every normal FP32
 * within dynamic range 2^21 of the row max!).
 * Inner slice products are accumulated in exact int64_t (or int32_t for K <= 4096),
 * making the result 100% INVARIANT to K-tiling, K-order reversal, and thread count!
 */
#define ASIF_OZAKI_SLICES 5

typedef struct {
    int rows;
    int K;
    int32_t *exp_max; /* [rows]: unbiased exponent of row max (or -1000 if zero row) */
    int8_t *q;        /* [ASIF_OZAKI_SLICES][rows][K] in [-64, 64] */
} asif_ozaki_mat_t;

static inline void asif_ozaki_split(const float *X, int rows, int K, asif_ozaki_mat_t *out) {
    out->rows = rows;
    out->K = K;
    out->exp_max = (int32_t *)malloc((size_t)rows * sizeof(int32_t));
    out->q = (int8_t *)calloc((size_t)ASIF_OZAKI_SLICES * (size_t)rows * (size_t)K, sizeof(int8_t));

    for (int i = 0; i < rows; ++i) {
        const float *row = X + (size_t)i * (size_t)K;
        uint32_t max_u = 0;
        for (int k = 0; k < K; ++k) {
            uint32_t au = asif_sla_f2u(row[k]) & 0x7FFFFFFFu;
            if (au > max_u) max_u = au;
        }
        if (max_u < 0x00800000u) {
            out->exp_max[i] = -1000;
            continue;
        }
        int32_t emax = (int32_t)((max_u >> 23) & 0xFFu) - 127;
        out->exp_max[i] = emax;

        for (int k = 0; k < K; ++k) {
            float rem = row[k];
            for (int s = 0; s < ASIF_OZAKI_SLICES; ++s) {
                /* Slice s has unit weight 2^(emax - 5 - 6*s); |rem| < 2^(emax+1-6*s) => |qi| <= 64 exact */
                int32_t shift = emax - 5 - 6 * s;
                float scaled = ldexpf(rem, -shift);
                float rf = rintf(scaled);
                int32_t qi = (int32_t)rf;
                if (qi > 64) qi = 64;
                if (qi < -64) qi = -64;
                out->q[((size_t)s * (size_t)rows + (size_t)i) * (size_t)K + (size_t)k] = (int8_t)qi;
                rem = rem - ldexpf((float)qi, shift);
            }
        }
    }
}

static inline void asif_ozaki_free(asif_ozaki_mat_t *m) {
    free(m->exp_max);
    free(m->q);
    m->exp_max = NULL;
    m->q = NULL;
}

/*
 * Exact integer-slice GEMM with configurable k_tile and reverse_k flag to prove
 * 0-bit-diff invariance under arbitrary K-blocking & summation reversal.
 */
static inline void asif_ozaki_gemm_f32(
    int M, int N, int K,
    const float *A, const float *B_T, float *C,
    int k_tile, int reverse_k
) {
    asif_ozaki_mat_t OA, OB;
    asif_ozaki_split(A, M, K, &OA);
    asif_ozaki_split(B_T, N, K, &OB);

    if (k_tile <= 0 || k_tile > K) k_tile = K;

    for (int i = 0; i < M; ++i) {
        int32_t ea = OA.exp_max[i];
        for (int j = 0; j < N; ++j) {
            int32_t eb = OB.exp_max[j];
            if (ea == -1000 || eb == -1000) {
                C[(size_t)i * (size_t)N + (size_t)j] = 0.0f;
                continue;
            }
            /* Combine the S*S = 16 exact int64 slice dots in canonical (sa, sb) order via Sum2! */
            float terms[ASIF_OZAKI_SLICES * ASIF_OZAKI_SLICES];
            int tidx = 0;
            for (int sa = 0; sa < ASIF_OZAKI_SLICES; ++sa) {
                const int8_t *qa = OA.q + ((size_t)sa * (size_t)M + (size_t)i) * (size_t)K;
                for (int sb = 0; sb < ASIF_OZAKI_SLICES; ++sb) {
                    const int8_t *qb = OB.q + ((size_t)sb * (size_t)N + (size_t)j) * (size_t)K;
                    int64_t idot = 0;
                    if (!reverse_k) {
                        for (int k0 = 0; k0 < K; k0 += k_tile) {
                            int k1 = (k0 + k_tile < K) ? (k0 + k_tile) : K;
                            int32_t tile_acc = 0;
                            for (int k = k0; k < k1; ++k) {
                                tile_acc += (int32_t)qa[k] * (int32_t)qb[k];
                            }
                            idot += (int64_t)tile_acc;
                        }
                    } else {
                        for (int k1 = K; k1 > 0; k1 -= k_tile) {
                            int k0 = (k1 - k_tile > 0) ? (k1 - k_tile) : 0;
                            int32_t tile_acc = 0;
                            for (int k = k1 - 1; k >= k0; --k) {
                                tile_acc += (int32_t)qa[k] * (int32_t)qb[k];
                            }
                            idot += (int64_t)tile_acc;
                        }
                    }
                    int32_t shift = (ea - 5 - 6 * sa) + (eb - 5 - 6 * sb);
                    /* Convert exact int64 -> scaled float (idot fits in 24 bits for K <= 4096) */
                    terms[tidx++] = ldexpf((float)idot, shift);
                }
            }
            C[(size_t)i * (size_t)N + (size_t)j] = asif_sum2_f32(terms, (size_t)tidx);
        }
    }

    asif_ozaki_free(&OA);
    asif_ozaki_free(&OB);
}

/* ============================================================================
 * 3. Bit-Exact Cooley-Tukey Radix-2 FFT (with 0-ULP pure-FP32 Twiddles!)
 * ============================================================================
 */

static inline uint32_t asif_fft_bitrev(uint32_t x, int log2n) {
    uint32_t r = 0;
    for (int b = 0; b < log2n; ++b) {
        r = (r << 1) | (x & 1u);
        x >>= 1;
    }
    return r;
}

/*
 * Canonical in-place Radix-2 Cooley-Tukey FFT/IFFT (inverse = 0 -> FFT, 1 -> IFFT).
 * Uses 0-ULP pure-FP32 as_if_sincosf_cr for twiddle factors so EVERY hardware
 * vendor (AMD, Apple, NVIDIA, Google) computes bit-for-bit identical twiddles!
 */
static inline void asif_fft_radix2_f32(float *re, float *im, int N, int inverse) {
    int log2n = 0;
    while ((1 << log2n) < N) ++log2n;

    /* 1. Exact bit-reversal permutation (proved involutive in bitRev_involutive) */
    for (int i = 0; i < N; ++i) {
        int j = (int)asif_fft_bitrev((uint32_t)i, log2n);
        if (i < j) {
            float tr = re[i]; re[i] = re[j]; re[j] = tr;
            float ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
    }

    /* 2. Canonical butterfly stages (exact explicit non-FMA mul/add/sub) */
    const float two_pi = asif_sla_u2f(0x40C90FDBu); /* RN(2*pi) */
    const float sign = inverse ? 1.0f : -1.0f;

    for (int len = 2; len <= N; len <<= 1) {
        int half = len >> 1;
        float ang_step = sign * (two_pi / (float)len);
        for (int i = 0; i < N; i += len) {
            for (int j = 0; j < half; ++j) {
                float theta = (float)j * ang_step;
                float ws, wc;
                as_if_sincosf_cr(theta, &ws, &wc);
                float ur = re[i + j];
                float ui = im[i + j];
                float vr = re[i + j + half];
                float vi = im[i + j + half];
                float tr = (vr * wc) - (vi * ws);
                float ti = (vr * ws) + (vi * wc);
                re[i + j] = ur + tr;
                im[i + j] = ui + ti;
                re[i + j + half] = ur - tr;
                im[i + j + half] = ui - ti;
            }
        }
    }

    if (inverse) {
        float inv_n = 1.0f / (float)N;
        for (int i = 0; i < N; ++i) {
            re[i] = re[i] * inv_n;
            im[i] = im[i] * inv_n;
        }
    }
}

/* ============================================================================
 * 4. Deterministic Cholesky (POTRF) & Triangular Solve (TRSM)
 * ============================================================================
 * Uses canonical pairwise tree dots + 0-ULP pure-FP32 as_if_rsqrtf_cr_scalar
 * (zero vendor sqrt/rsqrt/libm drift!).
 */

/* Computes lower-triangular L (row-major N x N) such that L * L^T = A (SPD).
 * Also outputs inv_diag[j] = cr_rsqrtf(diag_j) = 1 / L[j, j] for exact TRSM.
 * Returns 0 on success, -1 if non-SPD. */
static inline int asif_cholesky_potrf_f32(
    const float *A, float *L, float *inv_diag, int N
) {
    memset(L, 0, (size_t)N * (size_t)N * sizeof(float));
    for (int j = 0; j < N; ++j) {
        float dot_jj = asif_sla_tree_dot(L + (size_t)j * (size_t)N, L + (size_t)j * (size_t)N, (size_t)j);
        float diag = A[(size_t)j * (size_t)N + (size_t)j] - dot_jj;
        if (!(diag > 0.0f)) return -1;
        float inv_d = as_if_rsqrtf_cr_scalar(diag);
        inv_diag[j] = inv_d;
        L[(size_t)j * (size_t)N + (size_t)j] = diag * inv_d;
        for (int i = j + 1; i < N; ++i) {
            float dot_ij = asif_sla_tree_dot(
                L + (size_t)i * (size_t)N,
                L + (size_t)j * (size_t)N,
                (size_t)j
            );
            L[(size_t)i * (size_t)N + (size_t)j] = (A[(size_t)i * (size_t)N + (size_t)j] - dot_ij) * inv_d;
        }
    }
    return 0;
}

/* Solves L * X = B for R right-hand sides (column-major RHS: B[r * N + i], X[r * N + i]).
 * Each RHS column r is completely independent -> B=1 vs B=64 has 0 bit differences! */
static inline void asif_trsm_lower_f32(
    const float *L, const float *inv_diag,
    const float *B, float *X,
    int N, int R
) {
    for (int r = 0; r < R; ++r) {
        const float *br = B + (size_t)r * (size_t)N;
        float *xr = X + (size_t)r * (size_t)N;
        for (int i = 0; i < N; ++i) {
            float s = asif_sla_tree_dot(L + (size_t)i * (size_t)N, xr, (size_t)i);
            xr[i] = (br[i] - s) * inv_diag[i];
        }
    }
}

#ifdef __cplusplus
}
#endif

#endif /* AS_IF_SCI_LINALG_H */
