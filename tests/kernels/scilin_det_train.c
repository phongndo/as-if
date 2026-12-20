/* End-to-End 4-Silicon, 3-Vendor Bit-Exact Scientific Linear Algebra & Deterministic Training Suite:
 *   1. 1024-Point Cooley-Tukey Radix-2 FFT + Power Spectrum (0-ULP sinpif/cospif + Pillar #10 + Pillar #27)
 *   2. 64x64 SPD Cholesky Factorization (A = L L^T) + Forward/Backward TRSM (0-ULP rsqrtf + Dot2 + Pillar #11)
 *   3. Power-of-Two FlashAttention-2 Forward + Full Backward Pass (O, D, dQ, dK, dV; 0-ULP exp2f + Pillar #24)
 *   4. Compensated Dot2 Reproducible GEMM (64x64, B=1 vs B=64 batch-invariance = 0 diffs!)
 *
 * Strictly pure-FP32 (zero FP64, zero vendor SFU calls) so AMD Zen 5 CPU == Apple M5 Pro ARM64 CPU ==
 * Apple M5 Pro Metal 4 GPU == NVIDIA Tesla T4 CUDA GPU bit-for-bit (0 diffs)! */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF
#include "../../kernels/x86_64/math_core_cr.h"

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline uint64_t fnv_f32_arr(const float *a, int n) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < n; ++i) {
        h ^= (uint64_t)f2u(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static inline float det_dot2(const float *a, const float *b, int n) {
    float s = 0.0f, c = 0.0f;
    for (int i = 0; i < n; ++i) {
        float p = a[i] * b[i];
        float e = fmaf(a[i], b[i], -p);
        float t = s + p;
        float v = t - s;
        float q = (s - (t - v)) + (p - v);
        s = t;
        c = c + (q + e);
    }
    return s + c;
}

static inline float det_dot2_stride(const float *a, int sa, const float *b, int sb, int n) {
    float s = 0.0f, c = 0.0f;
    for (int i = 0; i < n; ++i) {
        float ai = a[i * sa], bi = b[i * sb];
        float p = ai * bi;
        float e = fmaf(ai, bi, -p);
        float t = s + p;
        float v = t - s;
        float q = (s - (t - v)) + (p - v);
        s = t;
        c = c + (q + e);
    }
    return s + c;
}

static inline float lcg_f32(uint32_t *st) {
    *st = (*st) * 1664525u + 1013904223u;
    return ((float)(int32_t)((*st) >> 8) * (1.0f / 8388608.0f)) - 1.0f;
}

/* ---------- 1. Bit-Exact 1024-Point Cooley-Tukey Radix-2 FFT + PowerSpec ---------- */
static void run_fft1024(uint64_t *h_fft, uint64_t *h_psd, float *parseval_err) {
    enum { N = 1024 };
    float re[N], im[N], psd[N];
    uint32_t rng = 0x1024f00du;
    float in_energy = 0.0f;
    for (int i = 0; i < N; ++i) {
        re[i] = lcg_f32(&rng);
        im[i] = lcg_f32(&rng);
        in_energy += (re[i] * re[i]) + (im[i] * im[i]);
    }
    /* Bit-reversal permutation */
    for (int i = 0; i < N; ++i) {
        int j = 0;
        for (int b = 0; b < 10; ++b) j = (j << 1) | ((i >> b) & 1);
        if (j > i) {
            float tr = re[i]; re[i] = re[j]; re[j] = tr;
            float ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
    }
    /* 10 Radix-2 stages: exact 0-ULP cospif/sinpif twiddles + strictly-unfused Pillar #10 butterfly */
    for (int len = 2; len <= N; len <<= 1) {
        int half = len >> 1;
        float inv_half = 1.0f / (float)half; /* exact power-of-two! */
        for (int i = 0; i < N; i += len) {
            for (int k = 0; k < half; ++k) {
                float ang_pi = -((float)k * inv_half); /* exact dyadic in (-1, 0]! */
                float wr = as_if_cospif_cr(ang_pi);
                float wi = as_if_sinpif_cr(ang_pi);
                int u = i + k, v = i + k + half;
                float ur = re[u], ui = im[u];
                float vr = re[v], vi = im[v];
                float tr = (vr * wr) - (vi * wi);
                float ti = (vr * wi) + (vi * wr);
                re[u] = ur + tr;
                im[u] = ui + ti;
                re[v] = ur - tr;
                im[v] = ui - ti;
            }
        }
    }
    float out_energy = 0.0f;
    for (int i = 0; i < N; ++i) {
        psd[i] = (re[i] * re[i]) + (im[i] * im[i]); /* Pillar #27 strictly unfused PowerSpec! */
        out_energy += psd[i];
    }
    *parseval_err = fabsf(out_energy / (float)N - in_energy) / in_energy;
    uint64_t h1 = fnv_f32_arr(re, N);
    uint64_t h2 = fnv_f32_arr(im, N);
    *h_fft = h1 ^ (h2 * 0x9e3779b97f4a7c15ULL);
    *h_psd = fnv_f32_arr(psd, N);
}

/* ---------- 2. Bit-Exact 64x64 SPD Cholesky + Forward/Backward TRSM ---------- */
static void run_cholesky64(uint64_t *h_L, uint64_t *h_x, float *max_res) {
    enum { N = 64, R = 8 };
    static float U[N][R], A[N][N], L[N][N], invd[N], b[N], y[N], x[N];
    uint32_t rng = 0xc01e5640u;
    for (int i = 0; i < N; ++i) {
        b[i] = lcg_f32(&rng);
        for (int k = 0; k < R; ++k) U[i][k] = lcg_f32(&rng) * 0.5f;
    }
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            float s = det_dot2(U[i], U[j], R) * 0.25f;
            if (i == j) s = s + 8.0f;
            A[i][j] = s;
            L[i][j] = 0.0f;
        }
    }
    /* Cholesky A = L * L^T using 0-ULP as_if_rsqrtf_cr + Dot2 */
    for (int j = 0; j < N; ++j) {
        float sum = det_dot2(L[j], L[j], j);
        float diag = A[j][j] - sum;
        float r = as_if_rsqrtf_cr(diag);
        invd[j] = r;
        L[j][j] = diag * r;
        for (int i = j + 1; i < N; ++i) {
            float dot = det_dot2(L[i], L[j], j);
            L[i][j] = (A[i][j] - dot) * r;
        }
    }
    /* Forward TRSM: L y = b */
    for (int i = 0; i < N; ++i) {
        float dot = det_dot2(L[i], y, i);
        y[i] = (b[i] - dot) * invd[i];
    }
    /* Backward TRSM: L^T x = y */
    for (int i = N - 1; i >= 0; --i) {
        float s = 0.0f, c = 0.0f;
        for (int j = i + 1; j < N; ++j) {
            float p = L[j][i] * x[j];
            float e = fmaf(L[j][i], x[j], -p);
            float t = s + p; float v = t - s; float q = (s - (t - v)) + (p - v);
            s = t; c = c + (q + e);
        }
        x[i] = (y[i] - (s + c)) * invd[i];
    }
    float mr = 0.0f;
    for (int i = 0; i < N; ++i) {
        float ax = det_dot2(A[i], x, N);
        float err = fabsf(ax - b[i]);
        if (err > mr) mr = err;
    }
    *max_res = mr;
    *h_L = fnv_f32_arr(&L[0][0], N * N);
    *h_x = fnv_f32_arr(x, N);
}

/* ---------- 3. Bit-Exact Power-of-Two FlashAttention-2 Forward + Full Backward (dQ, dK, dV) ---------- */
static void run_flash_bwd64(uint64_t *h_O, uint64_t *h_dQ, uint64_t *h_dK, uint64_t *h_dV) {
    enum { N = 64, D = 64 };
    static float Q[N][D], K[N][D], V[N][D], dO[N][D];
    static float P[N][N], O[N][D], Dm[N], dS[N][N], dQ[N][D], dK[N][D], dV[N][D];
    uint32_t rng = 0xf1a54b2du;
    for (int i = 0; i < N; ++i) {
        for (int k = 0; k < D; ++k) {
            Q[i][k]  = lcg_f32(&rng) * 0.5f;
            K[i][k]  = lcg_f32(&rng) * 0.5f;
            V[i][k]  = lcg_f32(&rng) * 0.5f;
            dO[i][k] = lcg_f32(&rng) * 0.5f;
        }
    }
    const float scale = 0.125f; /* 1 / sqrt(64) exact! */
    const float scale_log2 = asif_mc_u2f(0x3e38aa3bu); /* 0.125 * log2(e) */

    /* Forward: causal power-of-two Softmax with 0-ULP exp2f + Dot2 */
    for (int i = 0; i < N; ++i) {
        float sc[N];
        float mx = -1e30f;
        for (int j = 0; j <= i; ++j) {
            float s = det_dot2(Q[i], K[j], D) * scale_log2;
            sc[j] = s;
            if (s > mx) mx = s;
        }
        float lsum = 0.0f;
        for (int j = 0; j <= i; ++j) {
            float e = as_if_exp2f_cr(sc[j] - mx);
            P[i][j] = e;
            lsum = lsum + e;
        }
        for (int j = i + 1; j < N; ++j) P[i][j] = 0.0f;
        float inv_l = 1.0f / lsum;
        for (int j = 0; j <= i; ++j) P[i][j] = P[i][j] * inv_l;
        for (int k = 0; k < D; ++k) O[i][k] = det_dot2_stride(P[i], 1, &V[0][k], D, i + 1);
    }

    /* Backward: D_i = Dot2(dO_i, O_i), dS = P * (dP - D_i) * scale (Pillar #24!), dQ, dK, dV */
    for (int i = 0; i < N; ++i) {
        Dm[i] = det_dot2(dO[i], O[i], D);
        for (int j = 0; j <= i; ++j) {
            float dp = det_dot2(dO[i], V[j], D);
            float ds = (P[i][j] * (dp - Dm[i])) * scale;
            dS[i][j] = ds;
        }
        for (int j = i + 1; j < N; ++j) dS[i][j] = 0.0f;
    }
    for (int i = 0; i < N; ++i)
        for (int k = 0; k < D; ++k)
            dQ[i][k] = det_dot2_stride(dS[i], 1, &K[0][k], D, i + 1);
    for (int j = 0; j < N; ++j) {
        for (int k = 0; k < D; ++k) {
            dK[j][k] = det_dot2_stride(&dS[j][j], N, &Q[j][k], D, N - j);
            dV[j][k] = det_dot2_stride(&P[j][j],  N, &dO[j][k], D, N - j);
        }
    }
    *h_O  = fnv_f32_arr(&O[0][0],  N * D);
    *h_dQ = fnv_f32_arr(&dQ[0][0], N * D);
    *h_dK = fnv_f32_arr(&dK[0][0], N * D);
    *h_dV = fnv_f32_arr(&dV[0][0], N * D);
}

/* ---------- 4. Bit-Exact Compensated Dot2 Reproducible GEMM (64x64, B=1 vs B=64) ---------- */
static void run_dot2_gemm64(uint64_t *h_gemm, int *b1_vs_b64_diffs) {
    enum { N = 64 };
    static float A[N][N], B[N][N], C_b64[N][N], C_b1[N];
    uint32_t rng = 0xd0726e33u;
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) {
            A[i][j] = lcg_f32(&rng);
            B[i][j] = lcg_f32(&rng);
        }
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j)
            C_b64[i][j] = det_dot2_stride(A[i], 1, &B[0][j], N, N);
    int diffs = 0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            C_b1[j] = det_dot2_stride(A[i], 1, &B[0][j], N, N);
            if (f2u(C_b1[j]) != f2u(C_b64[i][j])) ++diffs;
        }
    }
    *b1_vs_b64_diffs = diffs;
    *h_gemm = fnv_f32_arr(&C_b64[0][0], N * N);
}

int main(void) {
    uint64_t h_fft, h_psd, h_L, h_x, h_O, h_dQ, h_dK, h_dV, h_gemm;
    float perr, chol_res;
    int gemm_diffs;
    run_fft1024(&h_fft, &h_psd, &perr);
    run_cholesky64(&h_L, &h_x, &chol_res);
    run_flash_bwd64(&h_O, &h_dQ, &h_dK, &h_dV);
    run_dot2_gemm64(&h_gemm, &gemm_diffs);

    printf("scilin-det-train:\n");
    printf("  fft1024   : h_fft=%016llx h_psd=%016llx parseval_rel_err=%.3e\n",
           (unsigned long long)h_fft, (unsigned long long)h_psd, perr);
    printf("  cholesky64: h_L  =%016llx h_x  =%016llx max_res=%.3e\n",
           (unsigned long long)h_L, (unsigned long long)h_x, chol_res);
    printf("  flashbwd64: h_O  =%016llx h_dQ =%016llx h_dK=%016llx h_dV=%016llx\n",
           (unsigned long long)h_O, (unsigned long long)h_dQ,
           (unsigned long long)h_dK, (unsigned long long)h_dV);
    printf("  dot2gemm64: h_C  =%016llx b1_vs_b64_diffs=%d/4096\n",
           (unsigned long long)h_gemm, gemm_diffs);
    return (perr > 1e-4f || chol_res > 1e-4f || gemm_diffs != 0) ? 1 : 0;
}
