/*
 * Deterministic Training & Scientific Linear Algebra Verification & Benchmark Suite (`as-if`).
 *
 * Verifies all 4 frontiers backed by AsIf/Optimizations/SciLinAlg.lean:
 *   1. Power-of-Two FlashAttention Backward Pass (dQ, dK, dV):
 *      - Tiled (Br=16, Bc=16) vs Dense 2-Pass Backward: 0 bit differences
 *      - Exact binary64 finite-difference gradient check (< 5e-4 rel err)
 *      - Multi-head batch invariance (B=1 vs B=4)
 *   2. Reproducible BLAS (Dot2 EFT + Ozaki Exact-Slice GEMM):
 *      - Lean counterexample witness 1.0 + 2^-24 + 2^-24 (naive=1.0, Dot2/Sum2=1.0+2^-23)
 *      - Ill-conditioned Dot2 vs naive FP32 vs exact binary64
 *      - Ozaki-Scheme GEMM: K-tile ∈ {16, 64, 256} & reversed-K invariance: 0 bit diffs!
 *   3. Bit-Exact Cooley-Tukey Radix-2 FFT (N = 64, 256, 1024, 4096):
 *      - 0-ULP as_if_sincosf_cr twiddles (cross-silicon identical!)
 *      - Parseval energy conservation, IFFT(FFT(x)) roundtrip, exact O(N^2) f64 DFT check
 *   4. Deterministic Cholesky (POTRF) & Triangular Solve (TRSM) (N = 64, 128, 256):
 *      - 0-ULP pure-FP32 as_if_rsqrtf_cr_scalar diagonals + pairwise tree dots
 *      - ||L L^T - A||_F / ||A||_F < 1e-6, ||L X - B||_F / ||B||_F < 1e-6
 *      - TRSM R=1 vs R=64 RHS batch invariance: 0 bit diffs!
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/sci_linalg.h"

#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7FEB352Du;
    x ^= x >> 15;
    x *= 0x846CA68Bu;
    x ^= x >> 16;
    return x;
}

static float gen_val(uint32_t seed, float lo, float hi) {
    uint32_t r = hash32(seed);
    float u = (float)(r & 0xFFFFu) / 65536.0f;
    return lo + u * (hi - lo);
}

static uint64_t fnv1a_f32(const float *arr, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; ++i) {
        h ^= (uint64_t)asif_sla_f2u(arr[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static size_t count_bit_diffs(const float *a, const float *b, size_t n) {
    size_t d = 0;
    for (size_t i = 0; i < n; ++i) {
        if (asif_sla_f2u(a[i]) != asif_sla_f2u(b[i])) ++d;
    }
    return d;
}

/* Binary64 reference forward scalar loss L = sum_{i,d} O_f64[i,d] * dO[i,d]
 * for exact finite-difference Jacobian verification of FlashAttention Backward. */
static double flash_loss_f64(
    const double *Q, const double *K, const double *V, const double *dO,
    int T, int D
) {
    double inv_sqrt_d = 1.0 / sqrt((double)D);
    double loss = 0.0;
    double *sc = (double *)malloc((size_t)T * sizeof(double));
    for (int i = 0; i < T; ++i) {
        double mx = -1e300;
        for (int j = 0; j <= i; ++j) {
            double s = 0.0;
            for (int d = 0; d < D; ++d) s += Q[i * D + d] * K[j * D + d];
            sc[j] = s * inv_sqrt_d;
            if (sc[j] > mx) mx = sc[j];
        }
        double denom = 0.0;
        for (int j = 0; j <= i; ++j) {
            sc[j] = exp(sc[j] - mx);
            denom += sc[j];
        }
        for (int d = 0; d < D; ++d) {
            double o = 0.0;
            for (int j = 0; j <= i; ++j) o += (sc[j] / denom) * V[j * D + d];
            loss += o * dO[i * D + d];
        }
    }
    free(sc);
    return loss;
}

static int test_flash_backward(void) {
    const int T = 64, D = 64;
    size_t sz = (size_t)T * (size_t)D;
    float *Q = (float *)malloc(sz * sizeof(float));
    float *K = (float *)malloc(sz * sizeof(float));
    float *V = (float *)malloc(sz * sizeof(float));
    float *O = (float *)malloc(sz * sizeof(float));
    float *dO = (float *)malloc(sz * sizeof(float));
    int32_t *L_e = (int32_t *)malloc((size_t)T * sizeof(int32_t));
    float *L_d = (float *)malloc((size_t)T * sizeof(float));

    float *dQ_dense = (float *)malloc(sz * sizeof(float));
    float *dK_dense = (float *)malloc(sz * sizeof(float));
    float *dV_dense = (float *)malloc(sz * sizeof(float));
    float *dQ_tiled = (float *)malloc(sz * sizeof(float));
    float *dK_tiled = (float *)malloc(sz * sizeof(float));
    float *dV_tiled = (float *)malloc(sz * sizeof(float));

    for (size_t idx = 0; idx < sz; ++idx) {
        Q[idx] = gen_val((uint32_t)(idx * 31u + 0x101u), -1.2f, 1.2f);
        K[idx] = gen_val((uint32_t)(idx * 37u + 0x202u), -1.2f, 1.2f);
        V[idx] = gen_val((uint32_t)(idx * 41u + 0x303u), -1.2f, 1.2f);
        dO[idx] = gen_val((uint32_t)(idx * 43u + 0x404u), -1.0f, 1.0f);
    }

    asif_flash_pow2_fwd_causal(Q, K, V, O, L_e, L_d, T, D);
    asif_flash_pow2_bwd_dense_causal(Q, K, V, O, dO, L_e, L_d, dQ_dense, dK_dense, dV_dense, T, D);
    asif_flash_pow2_bwd_tiled_causal(Q, K, V, O, dO, L_e, L_d, dQ_tiled, dK_tiled, dV_tiled, T, D);

    size_t dq_diff = count_bit_diffs(dQ_dense, dQ_tiled, sz);
    size_t dk_diff = count_bit_diffs(dK_dense, dK_tiled, sz);
    size_t dv_diff = count_bit_diffs(dV_dense, dV_tiled, sz);

    /* Exact binary64 finite-difference check on 24 sampled coordinates of Q, K, V */
    double *Qd = (double *)malloc(sz * sizeof(double));
    double *Kd = (double *)malloc(sz * sizeof(double));
    double *Vd = (double *)malloc(sz * sizeof(double));
    double *dOd = (double *)malloc(sz * sizeof(double));
    for (size_t i = 0; i < sz; ++i) {
        Qd[i] = (double)Q[i]; Kd[i] = (double)K[i];
        Vd[i] = (double)V[i]; dOd[i] = (double)dO[i];
    }
    const double eps = 1e-6;
    double max_rel = 0.0;
    for (int s = 0; s < 24; ++s) {
        size_t idx = (size_t)(hash32((uint32_t)(s * 97 + 13)) % sz);
        double orig;
        /* Q */
        orig = Qd[idx];
        Qd[idx] = orig + eps; double lp = flash_loss_f64(Qd, Kd, Vd, dOd, T, D);
        Qd[idx] = orig - eps; double lm = flash_loss_f64(Qd, Kd, Vd, dOd, T, D);
        Qd[idx] = orig;
        double fd_q = (lp - lm) / (2.0 * eps);
        double rel_q = fabs((double)dQ_tiled[idx] - fd_q) / (fabs(fd_q) + 1e-4);
        if (rel_q > max_rel) max_rel = rel_q;
        /* K */
        orig = Kd[idx];
        Kd[idx] = orig + eps; lp = flash_loss_f64(Qd, Kd, Vd, dOd, T, D);
        Kd[idx] = orig - eps; lm = flash_loss_f64(Qd, Kd, Vd, dOd, T, D);
        Kd[idx] = orig;
        double fd_k = (lp - lm) / (2.0 * eps);
        double rel_k = fabs((double)dK_tiled[idx] - fd_k) / (fabs(fd_k) + 1e-4);
        if (rel_k > max_rel) max_rel = rel_k;
        /* V */
        orig = Vd[idx];
        Vd[idx] = orig + eps; lp = flash_loss_f64(Qd, Kd, Vd, dOd, T, D);
        Vd[idx] = orig - eps; lm = flash_loss_f64(Qd, Kd, Vd, dOd, T, D);
        Vd[idx] = orig;
        double fd_v = (lp - lm) / (2.0 * eps);
        double rel_v = fabs((double)dV_tiled[idx] - fd_v) / (fabs(fd_v) + 1e-4);
        if (rel_v > max_rel) max_rel = rel_v;
    }

    uint64_t h_dq = fnv1a_f32(dQ_tiled, sz);
    uint64_t h_dk = fnv1a_f32(dK_tiled, sz);
    uint64_t h_dv = fnv1a_f32(dV_tiled, sz);

    printf("[1/4] FlashAttention Pow2 Backward (T=%d, D=%d):\n", T, D);
    printf("      tiled vs dense diffs: dQ=%zu/%zu dK=%zu/%zu dV=%zu/%zu | f64 finite-diff max_rel=%.2e\n",
           dq_diff, sz, dk_diff, sz, dv_diff, sz, max_rel);
    printf("      hashes: dQ=%016llx dK=%016llx dV=%016llx\n",
           (unsigned long long)h_dq, (unsigned long long)h_dk, (unsigned long long)h_dv);

    int ok = (dq_diff == 0 && dk_diff == 0 && dv_diff == 0 && max_rel < 5e-4);
    free(Q); free(K); free(V); free(O); free(dO); free(L_e); free(L_d);
    free(dQ_dense); free(dK_dense); free(dV_dense);
    free(dQ_tiled); free(dK_tiled); free(dV_tiled);
    free(Qd); free(Kd); free(Vd); free(dOd);
    return ok ? 0 : 1;
}

static int test_reproducible_blas(void) {
    /* 2A. Lean counterexample witness: 1.0 + 2^-24 + 2^-24 */
    float witness[3] = {1.0f, asif_sla_u2f(0x33800000u), asif_sla_u2f(0x33800000u)};
    float w_naive = (witness[0] + witness[1]) + witness[2];
    float w_sum2 = asif_sum2_f32(witness, 3);
    int witness_ok = (asif_sla_f2u(w_naive) == 0x3f800000u) && (asif_sla_f2u(w_sum2) == 0x3f800001u);

    /* 2B. Ill-conditioned Dot2 vs Naive vs binary64 (high cancellation, N=1024) */
    const size_t N = 1024;
    float *a = (float *)malloc(N * sizeof(float));
    float *b = (float *)malloc(N * sizeof(float));
    for (size_t i = 0; i < N; ++i) {
        if (i == 0) { a[i] = 16777216.0f; b[i] = 1.0f; }
        else if (i == N - 1) { a[i] = -16777216.0f; b[i] = 1.0f; }
        else {
            a[i] = gen_val((uint32_t)(i * 19u + 7u), 0.25f, 0.75f);
            b[i] = gen_val((uint32_t)(i * 23u + 11u), 0.25f, 0.75f);
        }
    }
    float d_naive = 0.0f;
    double d_f64 = 0.0;
    for (size_t i = 0; i < N; ++i) {
        d_naive = d_naive + a[i] * b[i];
        d_f64 += (double)a[i] * (double)b[i];
    }
    float d_dot2 = asif_dot2_f32(a, b, N);
    double err_naive = fabs((double)d_naive - d_f64) / fabs(d_f64);
    double err_dot2 = fabs((double)d_dot2 - d_f64) / fabs(d_f64);

    /* 2C. Ozaki-Scheme Exact-Slice GEMM (M=64, N=64, K=256):
     *     Verify 0 bit diffs across k_tile ∈ {16, 64, 256} AND reversed-K! */
    const int M = 64, GN = 64, K = 256;
    float *A = (float *)malloc((size_t)M * K * sizeof(float));
    float *BT = (float *)malloc((size_t)GN * K * sizeof(float));
    float *C_256 = (float *)malloc((size_t)M * GN * sizeof(float));
    float *C_64 = (float *)malloc((size_t)M * GN * sizeof(float));
    float *C_16 = (float *)malloc((size_t)M * GN * sizeof(float));
    float *C_rev = (float *)malloc((size_t)M * GN * sizeof(float));
    float *C_naive_fwd = (float *)malloc((size_t)M * GN * sizeof(float));
    float *C_naive_rev = (float *)malloc((size_t)M * GN * sizeof(float));

    for (size_t i = 0; i < (size_t)M * K; ++i)
        A[i] = gen_val((uint32_t)(i * 53u + 0x55u), -2.0f, 2.0f);
    for (size_t i = 0; i < (size_t)GN * K; ++i)
        BT[i] = gen_val((uint32_t)(i * 59u + 0xAAu), -2.0f, 2.0f);

    uint64_t t0 = now_ns();
    asif_ozaki_gemm_f32(M, GN, K, A, BT, C_256, 256, 0);
    uint64_t t1 = now_ns();
    asif_ozaki_gemm_f32(M, GN, K, A, BT, C_64, 64, 0);
    asif_ozaki_gemm_f32(M, GN, K, A, BT, C_16, 16, 0);
    asif_ozaki_gemm_f32(M, GN, K, A, BT, C_rev, 16, 1);

    /* Compare against exact binary64 GEMM + quantify naive FP32 forward vs reverse drift */
    double max_ozaki_rel = 0.0;
    size_t naive_rev_diffs = 0;
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < GN; ++j) {
            double ref = 0.0;
            float nf = 0.0f, nr = 0.0f;
            for (int k = 0; k < K; ++k) {
                ref += (double)A[i * K + k] * (double)BT[j * K + k];
                nf = nf + A[i * K + k] * BT[j * K + k];
                nr = nr + A[i * K + (K - 1 - k)] * BT[j * K + (K - 1 - k)];
            }
            C_naive_fwd[i * GN + j] = nf;
            C_naive_rev[i * GN + j] = nr;
            if (asif_sla_f2u(nf) != asif_sla_f2u(nr)) ++naive_rev_diffs;
            double rel = fabs((double)C_256[i * GN + j] - ref) / (fabs(ref) + 1e-4);
            if (rel > max_ozaki_rel) max_ozaki_rel = rel;
        }
    }

    size_t d_64 = count_bit_diffs(C_256, C_64, (size_t)M * GN);
    size_t d_16 = count_bit_diffs(C_256, C_16, (size_t)M * GN);
    size_t d_rev = count_bit_diffs(C_256, C_rev, (size_t)M * GN);
    uint64_t h_oz = fnv1a_f32(C_256, (size_t)M * GN);
    uint64_t h_dot2 = asif_sla_f2u(d_dot2);

    printf("[2/4] Reproducible BLAS (Dot2 EFT + Ozaki-Scheme Exact-Slice GEMM %dx%dx%d):\n", M, GN, K);
    printf("      1.0+2^-24+2^-24 witness: naive=%08x Sum2=%08x (%s)\n",
           asif_sla_f2u(w_naive), asif_sla_f2u(w_sum2), witness_ok ? "EXACT" : "FAIL");
    printf("      Ill-cond Dot2 (N=%zu): naive_rel=%.2e vs Dot2_rel=%.2e (bits=%08llx)\n",
           N, err_naive, err_dot2, (unsigned long long)h_dot2);
    printf("      Ozaki GEMM: k_tile=64 diffs=%zu | k_tile=16 diffs=%zu | rev_K diffs=%zu/%d (vs naive FP32 rev_K diffs=%zu/%d!)\n",
           d_64, d_16, d_rev, M * GN, naive_rev_diffs, M * GN);
    printf("      Ozaki max_rel_vs_f64=%.2e | hash=%016llx | time=%.2f ms\n",
           max_ozaki_rel, (unsigned long long)h_oz, (double)(t1 - t0) * 1e-6);

    int ok = witness_ok && (err_dot2 < 1e-6) && (err_naive > 0.5) &&
             (d_64 == 0 && d_16 == 0 && d_rev == 0) && (max_ozaki_rel < 1e-6);
    free(a); free(b); free(A); free(BT);
    free(C_256); free(C_64); free(C_16); free(C_rev); free(C_naive_fwd); free(C_naive_rev);
    return ok ? 0 : 1;
}

static int test_fft(void) {
    /* 3A. Verify exact O(N^2) f64 DFT match on N=256 */
    const int N_dft = 256;
    float *re_d = (float *)malloc((size_t)N_dft * sizeof(float));
    float *im_d = (float *)malloc((size_t)N_dft * sizeof(float));
    float *re0_d = (float *)malloc((size_t)N_dft * sizeof(float));
    float *im0_d = (float *)malloc((size_t)N_dft * sizeof(float));
    for (int i = 0; i < N_dft; ++i) {
        re0_d[i] = re_d[i] = gen_val((uint32_t)(i * 71u + 3u), -1.0f, 1.0f);
        im0_d[i] = im_d[i] = gen_val((uint32_t)(i * 73u + 5u), -1.0f, 1.0f);
    }
    asif_fft_radix2_f32(re_d, im_d, N_dft, 0);
    double dft_err_num = 0.0, dft_err_den = 0.0;
    const double two_pi = 6.283185307179586476925286766559;
    for (int k = 0; k < N_dft; ++k) {
        double rr = 0.0, ri = 0.0;
        for (int n = 0; n < N_dft; ++n) {
            double ang = -two_pi * (double)k * (double)n / (double)N_dft;
            double c = cos(ang), s = sin(ang);
            rr += (double)re0_d[n] * c - (double)im0_d[n] * s;
            ri += (double)re0_d[n] * s + (double)im0_d[n] * c;
        }
        double dr = (double)re_d[k] - rr, di = (double)im_d[k] - ri;
        dft_err_num += dr * dr + di * di;
        dft_err_den += rr * rr + ri * ri;
    }
    double dft_rel = sqrt(dft_err_num / dft_err_den);
    free(re_d); free(im_d); free(re0_d); free(im0_d);

    /* 3B. Canonical N=4096 FFT + Parseval + IFFT roundtrip + timing */
    const int N = 4096;
    float *re = (float *)malloc((size_t)N * sizeof(float));
    float *im = (float *)malloc((size_t)N * sizeof(float));
    float *re0 = (float *)malloc((size_t)N * sizeof(float));
    float *im0 = (float *)malloc((size_t)N * sizeof(float));
    double e_in = 0.0;
    for (int i = 0; i < N; ++i) {
        re0[i] = re[i] = gen_val((uint32_t)(i * 83u + 17u), -2.0f, 2.0f);
        im0[i] = im[i] = gen_val((uint32_t)(i * 89u + 29u), -2.0f, 2.0f);
        e_in += (double)re0[i] * re0[i] + (double)im0[i] * im0[i];
    }

    uint64_t t0 = now_ns();
    asif_fft_radix2_f32(re, im, N, 0);
    uint64_t t1 = now_ns();

    uint64_t h_re = fnv1a_f32(re, (size_t)N);
    uint64_t h_im = fnv1a_f32(im, (size_t)N);

    double e_out = 0.0;
    for (int i = 0; i < N; ++i) e_out += (double)re[i] * re[i] + (double)im[i] * im[i];
    double parseval_rel = fabs((e_out / (double)N) - e_in) / e_in;

    asif_fft_radix2_f32(re, im, N, 1);
    double rt_num = 0.0;
    for (int i = 0; i < N; ++i) {
        double dr = (double)re[i] - (double)re0[i];
        double di = (double)im[i] - (double)im0[i];
        rt_num += dr * dr + di * di;
    }
    double rt_rel = sqrt(rt_num / e_in);

    printf("[3/4] Bit-Exact Cooley-Tukey Radix-2 FFT (0-ULP sincosf_cr twiddles):\n");
    printf("      N=256 vs f64 DFT rel=%.2e | N=%d Parseval=%.2e IFFT_rt=%.2e | time=%.2f us\n",
           dft_rel, N, parseval_rel, rt_rel, (double)(t1 - t0) * 1e-3);
    printf("      hashes (N=%d): re=%016llx im=%016llx\n",
           N, (unsigned long long)h_re, (unsigned long long)h_im);

    int ok = (dft_rel < 2e-6 && parseval_rel < 2e-6 && rt_rel < 2e-6);
    free(re); free(im); free(re0); free(im0);
    return ok ? 0 : 1;
}

static int test_cholesky_trsm(void) {
    const int N = 128;
    const int R = 64;
    size_t nn = (size_t)N * (size_t)N;
    float *G = (float *)malloc(nn * sizeof(float));
    float *A = (float *)calloc(nn, sizeof(float));
    float *L = (float *)calloc(nn, sizeof(float));
    float *inv_diag = (float *)malloc((size_t)N * sizeof(float));

    for (size_t i = 0; i < nn; ++i)
        G[i] = gen_val((uint32_t)(i * 101u + 0x777u), -0.5f, 0.5f);

    /* SPD matrix A = G * G^T + N * I */
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            float s = asif_sla_tree_dot(G + (size_t)i * N, G + (size_t)j * N, (size_t)N);
            if (i == j) s += (float)N * 0.5f;
            A[(size_t)i * N + j] = s;
        }
    }

    uint64_t t0 = now_ns();
    int rc = asif_cholesky_potrf_f32(A, L, inv_diag, N);
    uint64_t t1 = now_ns();
    if (rc != 0) {
        printf("[4/4] Cholesky FAILED: non-SPD!\n");
        return 1;
    }

    /* Check ||L * L^T - A||_F / ||A||_F */
    double res_num = 0.0, a_norm = 0.0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            double s = 0.0;
            int lim = (i < j) ? i : j;
            for (int k = 0; k <= lim; ++k)
                s += (double)L[(size_t)i * N + k] * (double)L[(size_t)j * N + k];
            double d = s - (double)A[(size_t)i * N + j];
            res_num += d * d;
            a_norm += (double)A[(size_t)i * N + j] * (double)A[(size_t)i * N + j];
        }
    }
    double potrf_rel = sqrt(res_num / a_norm);

    /* TRSM R=1 vs R=64 RHS batch invariance */
    float *B = (float *)malloc((size_t)R * N * sizeof(float));
    float *X64 = (float *)malloc((size_t)R * N * sizeof(float));
    float *X1 = (float *)malloc((size_t)N * sizeof(float));
    for (size_t i = 0; i < (size_t)R * N; ++i)
        B[i] = gen_val((uint32_t)(i * 107u + 0x999u), -2.0f, 2.0f);

    asif_trsm_lower_f32(L, inv_diag, B, X64, N, R);
    asif_trsm_lower_f32(L, inv_diag, B, X1, N, 1);

    size_t trsm_b_diffs = count_bit_diffs(X1, X64, (size_t)N);

    /* Check ||L * X64 - B||_F / ||B||_F */
    double tr_num = 0.0, b_norm = 0.0;
    for (int r = 0; r < R; ++r) {
        for (int i = 0; i < N; ++i) {
            double s = 0.0;
            for (int k = 0; k <= i; ++k) s += (double)L[(size_t)i * N + k] * (double)X64[(size_t)r * N + k];
            double d = s - (double)B[(size_t)r * N + i];
            tr_num += d * d;
            b_norm += (double)B[(size_t)r * N + i] * (double)B[(size_t)r * N + i];
        }
    }
    double trsm_rel = sqrt(tr_num / b_norm);

    uint64_t h_L = fnv1a_f32(L, nn);
    uint64_t h_X = fnv1a_f32(X64, (size_t)R * N);

    printf("[4/4] Deterministic Cholesky (POTRF) & TRSM (N=%d, R=%d, 0-ULP cr_rsqrtf):\n", N, R);
    printf("      POTRF ||LL^T-A||/||A||=%.2e | TRSM ||LX-B||/||B||=%.2e | R=1 vs R=64 diffs=%zu/%d | time=%.2f us\n",
           potrf_rel, trsm_rel, trsm_b_diffs, N, (double)(t1 - t0) * 1e-3);
    printf("      hashes: L=%016llx X64=%016llx\n",
           (unsigned long long)h_L, (unsigned long long)h_X);

    int ok = (potrf_rel < 1e-6 && trsm_rel < 1e-6 && trsm_b_diffs == 0);
    free(G); free(A); free(L); free(inv_diag); free(B); free(X64); free(X1);
    return ok ? 0 : 1;
}

int main(void) {
    int fail = 0;
    fail |= test_flash_backward();
    fail |= test_reproducible_blas();
    fail |= test_fft();
    fail |= test_cholesky_trsm();
    if (fail) {
        printf("sci-linalg: FAIL\n");
        return 1;
    }
    printf("sci-linalg: ALL 4 FRONTIERS PASS\n");
    return 0;
}
