/* Packed Q4_0 x Q8_0 projections. Each output accumulates blocks in order.
 * QuantDot.lean models the integer dot and row recurrence. QuantScale.lean
 * proves the guarded contraction for that recurrence. Packing, the cached
 * byte sum, instructions and thread scheduling need separate checks.
 *
 * ASIF_Q4_LAYOUT selects the baseline (0), VNNI columns (1), or columns
 * with checked FMA (2). Use one setting for all translation units. Build
 * with -fno-fast-math -ffp-contract=off and run with binary32 nearest-even
 * and gradual underflow. We compare score words, excluding FP flags. */
#ifndef AS_IF_LLM_QUANTGEMM_H
#define AS_IF_LLM_QUANTGEMM_H

#include "llm_quantdot.h"
#include <stdlib.h>

#ifndef ASIF_Q4_LAYOUT
#define ASIF_Q4_LAYOUT 0
#endif
_Static_assert(ASIF_Q4_LAYOUT == 0 || ASIF_Q4_LAYOUT == 1 || ASIF_Q4_LAYOUT == 2,
               "ASIF_Q4_LAYOUT must be 0, 1 or 2");
#if ASIF_Q4_LAYOUT
#if !defined(__x86_64__) || !defined(__AVX512VNNI__) || !defined(__AVX512VL__) || !defined(__AVX512BW__)
#error "Q4 column dispatch requires x86-64 AVX-512 VNNI, VL and BW"
#endif
#ifdef __FAST_MATH__
#error "Q4 column dispatch requires -fno-fast-math -ffp-contract=off"
#endif
#include "q4_columns.h"
#endif

#pragma STDC FP_CONTRACT OFF

/* ==================== Zen 5 AVX-512 VNNI 16-Row Packed Panels ==================== */
typedef struct __attribute__((aligned(64))) {
    uint8_t qs[4][64];   /* qs[g] = 4 rows (g*4..g*4+3) x 16 packed bytes = 1 ZMM */
    float   scales[16];  /* pre-permuted scales matching 4x4 transpose output order */
} AsIfQ4Panel16Blk;      /* 320 bytes = exact same footprint as 16 AsIfQ4Blocks! */

typedef struct {
#if ASIF_Q4_LAYOUT
    AsIfQ4Columns columns;      /* exclusive with panels16 */
#endif
    AsIfQ4Panel16Blk *panels16; /* [(M / 16) * nb] for the baseline VNNI layout */
    uint8_t *qs4;               /* [(M / 4) * nb * 64] for ARM64 SDOT 4-row panels */
    float   *sc4;               /* [(M / 4) * nb * 4]  for ARM64 SDOT 4-row panels */
    size_t   M;
    size_t   nb;
} AsIfQ4Packed;

static inline void asif_q4_packed_free(AsIfQ4Packed *P) {
    if (!P) return;
#if ASIF_Q4_LAYOUT
    asif_q4_columns_free(&P->columns);
#endif
    free(P->panels16);
    free(P->qs4);
    free(P->sc4);
    memset(P, 0, sizeof(*P));
}

/* Pack into fresh or previously freed storage. Retain W for row tails. */
static inline int asif_q4_pack(const AsIfQ4Block *W, size_t M, size_t nb, AsIfQ4Packed *out) {
#if ASIF_Q4_LAYOUT
    if (!out) return -1;
#endif
    memset(out, 0, sizeof(*out));
#if ASIF_Q4_LAYOUT
    if (!W || !M || !nb || M > SIZE_MAX / sizeof(*W) / nb) return -1;
#endif
    out->M = M;
    out->nb = nb;
#if defined(__x86_64__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)
#if ASIF_Q4_LAYOUT
    /* A failed allocation must reach the caller. Only an incomplete last
     * panel selects the baseline representation and its row-major tail. */
    if (!(M & 15u)) return asif_q4_columns_pack(W, M, nb, &out->columns);
#endif
    size_t n_panels = M / 16u;
    if (n_panels > 0) {
        void *ptr = NULL;
        if (posix_memalign(&ptr, 64, n_panels * nb * sizeof(AsIfQ4Panel16Blk)) != 0) return -1;
        AsIfQ4Panel16Blk *dst = (AsIfQ4Panel16Blk *)ptr;
        for (size_t p = 0; p < n_panels; p++) {
            for (size_t b = 0; b < nb; b++) {
                AsIfQ4Panel16Blk *blk = &dst[p * nb + b];
                for (size_t g = 0; g < 4; g++) {
                    for (size_t r = 0; r < 4; r++) {
                        size_t row = p * 16u + g * 4u + r;
                        memcpy(blk->qs[g] + r * 16u, W[row * nb + b].qs, 16);
                    }
                }
                for (size_t lane = 0; lane < 16; lane++) {
                    size_t row = p * 16u + (lane & 3u) * 4u + (lane >> 2);
                    blk->scales[lane] = W[row * nb + b].scale;
                }
            }
        }
        out->panels16 = dst;
    }
#elif defined(__aarch64__) && defined(__ARM_FEATURE_DOTPROD)
    size_t n_panels = M / 4u;
    if (n_panels > 0) {
        void *pq = NULL, *ps = NULL;
        if (posix_memalign(&pq, 64, n_panels * nb * 64u) != 0 ||
            posix_memalign(&ps, 64, n_panels * nb * 4u * sizeof(float)) != 0) {
            free(pq); free(ps); return -1;
        }
        uint8_t *dq = (uint8_t *)pq;
        float   *ds = (float *)ps;
        for (size_t p = 0; p < n_panels; p++) {
            for (size_t b = 0; b < nb; b++) {
                size_t idx = p * nb + b;
                for (size_t r = 0; r < 4; r++) {
                    size_t row = p * 4u + r;
                    memcpy(dq + idx * 64u + r * 16u, W[row * nb + b].qs, 16);
                    ds[idx * 4u + r] = W[row * nb + b].scale;
                }
            }
        }
        out->qs4 = dq;
        out->sc4 = ds;
    }
#else
    (void)W;
#endif
    return 0;
}

#if defined(__x86_64__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)

/* Exact 4x4 lane-transpose horizontal sum:
 * Input:  d0..d3 each hold 4 rows x 4 partial int32 sums in 128-bit lanes.
 * Output: 1 ZMM holding all 16 rows' exact int32 sums in involutive order
 *         [r0, r4, r8, r12, r1, r5, r9, r13, r2, r6, r10, r14, r3, r7, r11, r15]. */
static inline __m512i asif_vnni_reduce16(__m512i d0, __m512i d1, __m512i d2, __m512i d3) {
    __m512i s01 = _mm512_add_epi32(_mm512_unpacklo_epi32(d0, d1), _mm512_unpackhi_epi32(d0, d1));
    __m512i s23 = _mm512_add_epi32(_mm512_unpacklo_epi32(d2, d3), _mm512_unpackhi_epi32(d2, d3));
    return _mm512_add_epi32(_mm512_unpacklo_epi64(s01, s23), _mm512_unpackhi_epi64(s01, s23));
}

#define ASIF_VNNI_STEP_TOK(acc_v, xb_ptr, sw_v, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3) do { \
    __m512i xlo_ = _mm512_broadcast_i32x4(_mm_loadu_si128((const __m128i *)(xb_ptr)->qs)); \
    __m512i xhi_ = _mm512_broadcast_i32x4(_mm_loadu_si128((const __m128i *)((xb_ptr)->qs + 16))); \
    __m512i d0_  = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(zero, (wl0), xlo_), (wh0), xhi_); \
    __m512i d1_  = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(zero, (wl1), xlo_), (wh1), xhi_); \
    __m512i d2_  = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(zero, (wl2), xlo_), (wh2), xhi_); \
    __m512i d3_  = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(zero, (wl3), xlo_), (wh3), xhi_); \
    __m512i sum_ = _mm512_sub_epi32(asif_vnni_reduce16(d0_, d1_, d2_, d3_), \
                                    _mm512_set1_epi32(8 * (xb_ptr)->sum_q)); \
    __m512  sx_  = _mm512_set1_ps((xb_ptr)->scale); \
    (acc_v) = _mm512_add_ps((acc_v), _mm512_mul_ps(_mm512_mul_ps((sw_v), sx_), _mm512_cvtepi32_ps(sum_))); \
} while (0)

#define ASIF_VNNI_LOAD_W16(blk_p) \
    const __m512i p0 = _mm512_load_si512((const void *)(blk_p)->qs[0]); \
    const __m512i p1 = _mm512_load_si512((const void *)(blk_p)->qs[1]); \
    const __m512i p2 = _mm512_load_si512((const void *)(blk_p)->qs[2]); \
    const __m512i p3 = _mm512_load_si512((const void *)(blk_p)->qs[3]); \
    const __m512i wl0 = _mm512_and_si512(p0, mask0f); \
    const __m512i wh0 = _mm512_and_si512(_mm512_srli_epi16(p0, 4), mask0f); \
    const __m512i wl1 = _mm512_and_si512(p1, mask0f); \
    const __m512i wh1 = _mm512_and_si512(_mm512_srli_epi16(p1, 4), mask0f); \
    const __m512i wl2 = _mm512_and_si512(p2, mask0f); \
    const __m512i wh2 = _mm512_and_si512(_mm512_srli_epi16(p2, 4), mask0f); \
    const __m512i wl3 = _mm512_and_si512(p3, mask0f); \
    const __m512i wh3 = _mm512_and_si512(_mm512_srli_epi16(p3, 4), mask0f); \
    const __m512  sw  = _mm512_load_ps((blk_p)->scales)

static inline void asif_q4_panel16_t1(const AsIfQ4Panel16Blk *restrict panel,
                                      const AsIfQ8Block *restrict x0,
                                      float *restrict y0, size_t nb) {
    const __m512i mask0f = _mm512_set1_epi8(0x0F);
    const __m512i zero   = _mm512_setzero_si512();
    const __m512i unperm = _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    __m512 a0 = _mm512_setzero_ps();
    for (size_t b = 0; b < nb; b++) {
        ASIF_VNNI_LOAD_W16(&panel[b]);
        ASIF_VNNI_STEP_TOK(a0, &x0[b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
    }
    _mm512_storeu_ps(y0, _mm512_permutexvar_ps(unperm, a0));
}

static inline void asif_q4_panel16_t2(const AsIfQ4Panel16Blk *restrict panel,
                                      const AsIfQ8Block *restrict x0,
                                      const AsIfQ8Block *restrict x1,
                                      float *restrict y0, float *restrict y1, size_t nb) {
    const __m512i mask0f = _mm512_set1_epi8(0x0F);
    const __m512i zero   = _mm512_setzero_si512();
    const __m512i unperm = _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    __m512 a0 = _mm512_setzero_ps(), a1 = _mm512_setzero_ps();
    for (size_t b = 0; b < nb; b++) {
        ASIF_VNNI_LOAD_W16(&panel[b]);
        ASIF_VNNI_STEP_TOK(a0, &x0[b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a1, &x1[b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
    }
    _mm512_storeu_ps(y0, _mm512_permutexvar_ps(unperm, a0));
    _mm512_storeu_ps(y1, _mm512_permutexvar_ps(unperm, a1));
}

static inline void asif_q4_panel16_t4(const AsIfQ4Panel16Blk *restrict panel,
                                      const AsIfQ8Block *restrict xbase, size_t nb,
                                      float *restrict ybase, size_t M) {
    const __m512i mask0f = _mm512_set1_epi8(0x0F);
    const __m512i zero   = _mm512_setzero_si512();
    const __m512i unperm = _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    __m512 a0 = _mm512_setzero_ps(), a1 = _mm512_setzero_ps();
    __m512 a2 = _mm512_setzero_ps(), a3 = _mm512_setzero_ps();
    for (size_t b = 0; b < nb; b++) {
        ASIF_VNNI_LOAD_W16(&panel[b]);
        ASIF_VNNI_STEP_TOK(a0, &xbase[0 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a1, &xbase[1 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a2, &xbase[2 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a3, &xbase[3 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
    }
    _mm512_storeu_ps(ybase + 0 * M, _mm512_permutexvar_ps(unperm, a0));
    _mm512_storeu_ps(ybase + 1 * M, _mm512_permutexvar_ps(unperm, a1));
    _mm512_storeu_ps(ybase + 2 * M, _mm512_permutexvar_ps(unperm, a2));
    _mm512_storeu_ps(ybase + 3 * M, _mm512_permutexvar_ps(unperm, a3));
}

static inline void asif_q4_panel16_t8(const AsIfQ4Panel16Blk *restrict panel,
                                      const AsIfQ8Block *restrict xbase, size_t nb,
                                      float *restrict ybase, size_t M) {
    const __m512i mask0f = _mm512_set1_epi8(0x0F);
    const __m512i zero   = _mm512_setzero_si512();
    const __m512i unperm = _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    __m512 a0 = _mm512_setzero_ps(), a1 = _mm512_setzero_ps();
    __m512 a2 = _mm512_setzero_ps(), a3 = _mm512_setzero_ps();
    __m512 a4 = _mm512_setzero_ps(), a5 = _mm512_setzero_ps();
    __m512 a6 = _mm512_setzero_ps(), a7 = _mm512_setzero_ps();
    for (size_t b = 0; b < nb; b++) {
        ASIF_VNNI_LOAD_W16(&panel[b]);
        ASIF_VNNI_STEP_TOK(a0, &xbase[0 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a1, &xbase[1 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a2, &xbase[2 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a3, &xbase[3 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a4, &xbase[4 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a5, &xbase[5 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a6, &xbase[6 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a7, &xbase[7 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
    }
    _mm512_storeu_ps(ybase + 0 * M, _mm512_permutexvar_ps(unperm, a0));
    _mm512_storeu_ps(ybase + 1 * M, _mm512_permutexvar_ps(unperm, a1));
    _mm512_storeu_ps(ybase + 2 * M, _mm512_permutexvar_ps(unperm, a2));
    _mm512_storeu_ps(ybase + 3 * M, _mm512_permutexvar_ps(unperm, a3));
    _mm512_storeu_ps(ybase + 4 * M, _mm512_permutexvar_ps(unperm, a4));
    _mm512_storeu_ps(ybase + 5 * M, _mm512_permutexvar_ps(unperm, a5));
    _mm512_storeu_ps(ybase + 6 * M, _mm512_permutexvar_ps(unperm, a6));
    _mm512_storeu_ps(ybase + 7 * M, _mm512_permutexvar_ps(unperm, a7));
}

/* 16-row x 16-token register-tiled microkernel (256 output cells in 16 ZMM accumulators,
 * unpacking 16-row weights once for 16 tokens). */
static inline void asif_q4_panel16_t16(const AsIfQ4Panel16Blk *restrict panel,
                                       const AsIfQ8Block *restrict xbase, size_t nb,
                                       float *restrict ybase, size_t M) {
    const __m512i mask0f = _mm512_set1_epi8(0x0F);
    const __m512i zero   = _mm512_setzero_si512();
    const __m512i unperm = _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    __m512 a0  = _mm512_setzero_ps(), a1  = _mm512_setzero_ps();
    __m512 a2  = _mm512_setzero_ps(), a3  = _mm512_setzero_ps();
    __m512 a4  = _mm512_setzero_ps(), a5  = _mm512_setzero_ps();
    __m512 a6  = _mm512_setzero_ps(), a7  = _mm512_setzero_ps();
    __m512 a8  = _mm512_setzero_ps(), a9  = _mm512_setzero_ps();
    __m512 a10 = _mm512_setzero_ps(), a11 = _mm512_setzero_ps();
    __m512 a12 = _mm512_setzero_ps(), a13 = _mm512_setzero_ps();
    __m512 a14 = _mm512_setzero_ps(), a15 = _mm512_setzero_ps();
    for (size_t b = 0; b < nb; b++) {
        ASIF_VNNI_LOAD_W16(&panel[b]);
        ASIF_VNNI_STEP_TOK(a0,  &xbase[ 0 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a1,  &xbase[ 1 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a2,  &xbase[ 2 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a3,  &xbase[ 3 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a4,  &xbase[ 4 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a5,  &xbase[ 5 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a6,  &xbase[ 6 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a7,  &xbase[ 7 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a8,  &xbase[ 8 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a9,  &xbase[ 9 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a10, &xbase[10 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a11, &xbase[11 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a12, &xbase[12 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a13, &xbase[13 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a14, &xbase[14 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
        ASIF_VNNI_STEP_TOK(a15, &xbase[15 * nb + b], sw, wl0, wh0, wl1, wh1, wl2, wh2, wl3, wh3);
    }
    _mm512_storeu_ps(ybase +  0 * M, _mm512_permutexvar_ps(unperm, a0));
    _mm512_storeu_ps(ybase +  1 * M, _mm512_permutexvar_ps(unperm, a1));
    _mm512_storeu_ps(ybase +  2 * M, _mm512_permutexvar_ps(unperm, a2));
    _mm512_storeu_ps(ybase +  3 * M, _mm512_permutexvar_ps(unperm, a3));
    _mm512_storeu_ps(ybase +  4 * M, _mm512_permutexvar_ps(unperm, a4));
    _mm512_storeu_ps(ybase +  5 * M, _mm512_permutexvar_ps(unperm, a5));
    _mm512_storeu_ps(ybase +  6 * M, _mm512_permutexvar_ps(unperm, a6));
    _mm512_storeu_ps(ybase +  7 * M, _mm512_permutexvar_ps(unperm, a7));
    _mm512_storeu_ps(ybase +  8 * M, _mm512_permutexvar_ps(unperm, a8));
    _mm512_storeu_ps(ybase +  9 * M, _mm512_permutexvar_ps(unperm, a9));
    _mm512_storeu_ps(ybase + 10 * M, _mm512_permutexvar_ps(unperm, a10));
    _mm512_storeu_ps(ybase + 11 * M, _mm512_permutexvar_ps(unperm, a11));
    _mm512_storeu_ps(ybase + 12 * M, _mm512_permutexvar_ps(unperm, a12));
    _mm512_storeu_ps(ybase + 13 * M, _mm512_permutexvar_ps(unperm, a13));
    _mm512_storeu_ps(ybase + 14 * M, _mm512_permutexvar_ps(unperm, a14));
    _mm512_storeu_ps(ybase + 15 * M, _mm512_permutexvar_ps(unperm, a15));
}
#undef ASIF_VNNI_STEP_TOK
#undef ASIF_VNNI_LOAD_W16

#elif defined(__aarch64__) && defined(__ARM_FEATURE_DOTPROD)

static inline void asif_q4_panel4_t4(const uint8_t *restrict qs4, const float *restrict sc4,
                                     const AsIfQ8Block *restrict xbase, size_t nb,
                                     float *restrict ybase, size_t M) {
    const uint8x16_t mask0f = vdupq_n_u8(0x0F);
    const int8x16_t  bias8  = vdupq_n_s8(8);
    const int32x4_t  z32    = vdupq_n_s32(0);
    float32x4_t a0 = vdupq_n_f32(0.0f), a1 = vdupq_n_f32(0.0f);
    float32x4_t a2 = vdupq_n_f32(0.0f), a3 = vdupq_n_f32(0.0f);
    for (size_t b = 0; b < nb; b++) {
        const uint8_t *q = qs4 + b * 64u;
        uint8x16_t p0 = vld1q_u8(q + 0),  p1 = vld1q_u8(q + 16);
        uint8x16_t p2 = vld1q_u8(q + 32), p3 = vld1q_u8(q + 48);
        int8x16_t wl0 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p0, mask0f)), bias8);
        int8x16_t wh0 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p0, 4)), bias8);
        int8x16_t wl1 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p1, mask0f)), bias8);
        int8x16_t wh1 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p1, 4)), bias8);
        int8x16_t wl2 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p2, mask0f)), bias8);
        int8x16_t wh2 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p2, 4)), bias8);
        int8x16_t wl3 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p3, mask0f)), bias8);
        int8x16_t wh3 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p3, 4)), bias8);
        float32x4_t sw = vld1q_f32(sc4 + b * 4u);

#define ASIF_SDOT_TOK(acc_v, xb_p) do { \
        int8x16_t xl_ = vld1q_s8((xb_p)->qs); \
        int8x16_t xh_ = vld1q_s8((xb_p)->qs + 16); \
        int32x4_t r0_ = vdotq_s32(vdotq_s32(z32, wl0, xl_), wh0, xh_); \
        int32x4_t r1_ = vdotq_s32(vdotq_s32(z32, wl1, xl_), wh1, xh_); \
        int32x4_t r2_ = vdotq_s32(vdotq_s32(z32, wl2, xl_), wh2, xh_); \
        int32x4_t r3_ = vdotq_s32(vdotq_s32(z32, wl3, xl_), wh3, xh_); \
        int32x4_t d4_ = vpaddq_s32(vpaddq_s32(r0_, r1_), vpaddq_s32(r2_, r3_)); \
        float32x4_t sx_ = vdupq_n_f32((xb_p)->scale); \
        (acc_v) = vaddq_f32((acc_v), vmulq_f32(vmulq_f32(sw, sx_), vcvtq_f32_s32(d4_))); \
    } while (0)
        ASIF_SDOT_TOK(a0, &xbase[0 * nb + b]);
        ASIF_SDOT_TOK(a1, &xbase[1 * nb + b]);
        ASIF_SDOT_TOK(a2, &xbase[2 * nb + b]);
        ASIF_SDOT_TOK(a3, &xbase[3 * nb + b]);
#undef ASIF_SDOT_TOK
    }
    vst1q_f32(ybase + 0 * M, a0);
    vst1q_f32(ybase + 1 * M, a1);
    vst1q_f32(ybase + 2 * M, a2);
    vst1q_f32(ybase + 3 * M, a3);
}

/* 4-row x 8-token ARM64 SDOT microkernel (32 cells in 8 NEON accumulators,
 * unpacking 4-row weights once for 8 tokens). */
static inline void asif_q4_panel4_t8(const uint8_t *restrict qs4, const float *restrict sc4,
                                     const AsIfQ8Block *restrict xbase, size_t nb,
                                     float *restrict ybase, size_t M) {
    const uint8x16_t mask0f = vdupq_n_u8(0x0F);
    const int8x16_t  bias8  = vdupq_n_s8(8);
    const int32x4_t  z32    = vdupq_n_s32(0);
    float32x4_t a0 = vdupq_n_f32(0.0f), a1 = vdupq_n_f32(0.0f);
    float32x4_t a2 = vdupq_n_f32(0.0f), a3 = vdupq_n_f32(0.0f);
    float32x4_t a4 = vdupq_n_f32(0.0f), a5 = vdupq_n_f32(0.0f);
    float32x4_t a6 = vdupq_n_f32(0.0f), a7 = vdupq_n_f32(0.0f);
    for (size_t b = 0; b < nb; b++) {
        const uint8_t *q = qs4 + b * 64u;
        uint8x16_t p0 = vld1q_u8(q + 0),  p1 = vld1q_u8(q + 16);
        uint8x16_t p2 = vld1q_u8(q + 32), p3 = vld1q_u8(q + 48);
        int8x16_t wl0 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p0, mask0f)), bias8);
        int8x16_t wh0 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p0, 4)), bias8);
        int8x16_t wl1 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p1, mask0f)), bias8);
        int8x16_t wh1 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p1, 4)), bias8);
        int8x16_t wl2 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p2, mask0f)), bias8);
        int8x16_t wh2 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p2, 4)), bias8);
        int8x16_t wl3 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p3, mask0f)), bias8);
        int8x16_t wh3 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p3, 4)), bias8);
        float32x4_t sw = vld1q_f32(sc4 + b * 4u);

#define ASIF_SDOT_TOK8(acc_v, xb_p) do { \
        int8x16_t xl_ = vld1q_s8((xb_p)->qs); \
        int8x16_t xh_ = vld1q_s8((xb_p)->qs + 16); \
        int32x4_t r0_ = vdotq_s32(vdotq_s32(z32, wl0, xl_), wh0, xh_); \
        int32x4_t r1_ = vdotq_s32(vdotq_s32(z32, wl1, xl_), wh1, xh_); \
        int32x4_t r2_ = vdotq_s32(vdotq_s32(z32, wl2, xl_), wh2, xh_); \
        int32x4_t r3_ = vdotq_s32(vdotq_s32(z32, wl3, xl_), wh3, xh_); \
        int32x4_t d4_ = vpaddq_s32(vpaddq_s32(r0_, r1_), vpaddq_s32(r2_, r3_)); \
        float32x4_t sx_ = vdupq_n_f32((xb_p)->scale); \
        (acc_v) = vaddq_f32((acc_v), vmulq_f32(vmulq_f32(sw, sx_), vcvtq_f32_s32(d4_))); \
    } while (0)
        ASIF_SDOT_TOK8(a0, &xbase[0 * nb + b]);
        ASIF_SDOT_TOK8(a1, &xbase[1 * nb + b]);
        ASIF_SDOT_TOK8(a2, &xbase[2 * nb + b]);
        ASIF_SDOT_TOK8(a3, &xbase[3 * nb + b]);
        ASIF_SDOT_TOK8(a4, &xbase[4 * nb + b]);
        ASIF_SDOT_TOK8(a5, &xbase[5 * nb + b]);
        ASIF_SDOT_TOK8(a6, &xbase[6 * nb + b]);
        ASIF_SDOT_TOK8(a7, &xbase[7 * nb + b]);
#undef ASIF_SDOT_TOK8
    }
    vst1q_f32(ybase + 0 * M, a0);
    vst1q_f32(ybase + 1 * M, a1);
    vst1q_f32(ybase + 2 * M, a2);
    vst1q_f32(ybase + 3 * M, a3);
    vst1q_f32(ybase + 4 * M, a4);
    vst1q_f32(ybase + 5 * M, a5);
    vst1q_f32(ybase + 6 * M, a6);
    vst1q_f32(ybase + 7 * M, a7);
}

static inline void asif_q4_panel4_t1(const uint8_t *restrict qs4, const float *restrict sc4,
                                     const AsIfQ8Block *restrict x0,
                                     float *restrict y0, size_t nb) {
    const uint8x16_t mask0f = vdupq_n_u8(0x0F);
    const int8x16_t  bias8  = vdupq_n_s8(8);
    const int32x4_t  z32    = vdupq_n_s32(0);
    float32x4_t a0 = vdupq_n_f32(0.0f);
    for (size_t b = 0; b < nb; b++) {
        const uint8_t *q = qs4 + b * 64u;
        uint8x16_t p0 = vld1q_u8(q + 0),  p1 = vld1q_u8(q + 16);
        uint8x16_t p2 = vld1q_u8(q + 32), p3 = vld1q_u8(q + 48);
        int8x16_t xl = vld1q_s8(x0[b].qs), xh = vld1q_s8(x0[b].qs + 16);
        int32x4_t r0 = vdotq_s32(vdotq_s32(z32, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p0, mask0f)), bias8), xl),
                                 vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p0, 4)), bias8), xh);
        int32x4_t r1 = vdotq_s32(vdotq_s32(z32, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p1, mask0f)), bias8), xl),
                                 vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p1, 4)), bias8), xh);
        int32x4_t r2 = vdotq_s32(vdotq_s32(z32, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p2, mask0f)), bias8), xl),
                                 vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p2, 4)), bias8), xh);
        int32x4_t r3 = vdotq_s32(vdotq_s32(z32, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(p3, mask0f)), bias8), xl),
                                 vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8(p3, 4)), bias8), xh);
        int32x4_t d4 = vpaddq_s32(vpaddq_s32(r0, r1), vpaddq_s32(r2, r3));
        float32x4_t sw = vld1q_f32(sc4 + b * 4u);
        a0 = vaddq_f32(a0, vmulq_f32(vmulq_f32(sw, vdupq_n_f32(x0[b].scale)), vcvtq_f32_s32(d4)));
    }
    vst1q_f32(y0, a0);
}
#endif

/* W[M][nb], its immutable packing P (optional), X[B][nb] and Y[B][M]
 * occupy disjoint storage. Each sum_q is the exact sum of 32 signed bytes.
 * Concurrent calls may share the inputs and write disjoint ranges [r0,r1)
 * of each token. The SmolLM scheduler partitions by 16-row panels. */
static inline void asif_q4_packed_gemm_range(const AsIfQ4Block *restrict W,
                                             const AsIfQ4Packed *restrict P,
                                             const AsIfQ8Block *restrict X,
                                             float *restrict Y,
                                             size_t M, size_t nb, size_t B,
                                             size_t r0, size_t r1) {
#if ASIF_Q4_LAYOUT
    if (P && (P->M != M || P->nb != nb)) P = NULL;
    if (P && P->columns.panels && P->columns.M == M && P->columns.nb == nb &&
        asif_q4_columns_range(&P->columns, X, Y, B, r0, r1, ASIF_Q4_LAYOUT == 2) == 0)
        return;

    /* A partial panel can use the original rows. Invalid bounds or byte
     * counts rejected by columns must never reach unchecked pointer math. */
    if (!W || !X || !Y || !nb || !B || r0 >= r1 || r1 > M ||
        M > SIZE_MAX / sizeof(*W) / nb || B > SIZE_MAX / sizeof(*X) / nb ||
        B > SIZE_MAX / sizeof(*Y) / M) return;
#endif
    size_t m = r0;
#if defined(__x86_64__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)
    if (P && P->panels16 && (r0 & 15u) == 0u) {
        for (; m + 16u <= r1; m += 16u) {
            const AsIfQ4Panel16Blk *panel = P->panels16 + (m >> 4) * nb;
            size_t t = 0;
            for (; t + 16u <= B; t += 16u)
                asif_q4_panel16_t16(panel, X + t * nb, nb, Y + t * M + m, M);
            for (; t + 8u <= B; t += 8u)
                asif_q4_panel16_t8(panel, X + t * nb, nb, Y + t * M + m, M);
            for (; t + 4u <= B; t += 4u)
                asif_q4_panel16_t4(panel, X + t * nb, nb, Y + t * M + m, M);
            for (; t + 2u <= B; t += 2u)
                asif_q4_panel16_t2(panel, X + t * nb, X + (t + 1u) * nb,
                                   Y + t * M + m, Y + (t + 1u) * M + m, nb);
            for (; t < B; t++)
                asif_q4_panel16_t1(panel, X + t * nb, Y + t * M + m, nb);
        }
    }
#elif defined(__aarch64__) && defined(__ARM_FEATURE_DOTPROD)
    if (P && P->qs4 && (r0 & 3u) == 0u) {
        for (; m + 4u <= r1; m += 4u) {
            size_t p_off = (m >> 2) * nb;
            const uint8_t *qs = P->qs4 + p_off * 64u;
            const float   *sc = P->sc4 + p_off * 4u;
            size_t t = 0;
            for (; t + 8u <= B; t += 8u)
                asif_q4_panel4_t8(qs, sc, X + t * nb, nb, Y + t * M + m, M);
            for (; t + 4u <= B; t += 4u)
                asif_q4_panel4_t4(qs, sc, X + t * nb, nb, Y + t * M + m, M);
            for (; t < B; t++)
                asif_q4_panel4_t1(qs, sc, X + t * nb, Y + t * M + m, nb);
        }
    }
#else
    (void)P;
#endif
    if (m < r1) {
        for (size_t t = 0; t < B; t++)
            as_if_q4_q8_gemv_fast(W + m * nb, X + t * nb, Y + t * M + m, r1 - m, nb);
    }
}

#endif
