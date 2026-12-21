#define _POSIX_C_SOURCE 200809L
/* Exercise the SmolLM job slicer serially, including idle participants,
 * panel boundaries and matrices with a row-major tail. No model needed. */
#include <stdio.h>
#include <stdlib.h>

#if ASIF_Q4_LAYOUT != 1 && ASIF_Q4_LAYOUT != 2
#error "Build this test with ASIF_Q4_LAYOUT=1 or 2"
#endif

#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "q4_dispatch.c:%d failed %s\n", __LINE__, #x); exit(1); \
} } while (0)

static int fail_alloc;
static size_t allocated;
static void *test_alloc(size_t alignment, size_t size) {
    CHECK(alignment == 64 && size % alignment == 0);
    allocated += size;
    return fail_alloc ? NULL : aligned_alloc(alignment, size);
}

#define aligned_alloc test_alloc
#include "../../kernels/x86_64/q4_columns.h"
#undef aligned_alloc

/* Comparing scores alone would also pass if dispatch always used raw W. */
static size_t column_rows;
static int test_range(const AsIfQ4Columns *p, const AsIfQ8Block *X, float *Y,
                      size_t B, size_t r0, size_t r1, int allow_fma) {
    CHECK(allow_fma == (ASIF_Q4_LAYOUT == 2));
    int rc = asif_q4_columns_range(p, X, Y, B, r0, r1, allow_fma);
    if (!rc) column_rows += r1 - r0;
    return rc;
}

#define asif_q4_columns_range test_range
#include "../../kernels/x86_64/llm_smol.h"
#undef asif_q4_columns_range

enum { M = 64, NB = 3, B = 17 };
static AsIfQ4Block W[M * NB];
static AsIfQ8Block X[B * NB];
static _Alignas(64) float buf[3][B * M + 2];

static void compare(int k, size_t rows, size_t tokens, size_t r0, size_t r1) {
    CHECK(asif_f32_to_u32(buf[k][0]) == UINT32_MAX);
    for (size_t i = 0; i <= B * M; ++i) {
        size_t r = i % rows, t = i / rows;
        uint32_t want = UINT32_MAX;
        if (t < tokens && r0 <= r && r < r1)
            want = asif_f32_to_u32(as_if_q4_q8_dot_scalar(W + r * NB, X + t * NB, NB));
        CHECK(asif_f32_to_u32(buf[k][1 + i]) == want);
    }
}

static void sliced(AsIfQ4Packed *p, size_t tokens, int nt) {
    AsIfGemmJob job = {
        .mode = 2, .n_mats = 3, .X = X, .nb = NB, .B = tokens,
        .Wm = {W, W, W}, .Pm = {p, p + 1, p + 2}, .Mm = {M, 35, 16},
        .Ym = {buf[0] + 1, buf[1] + 1, buf[2] + 1},
    };
    column_rows = 0;
    memset(buf, 0xff, sizeof(buf));
    for (int t = nt - 1; t >= 0; --t) asif_gemm_slice(&job, t, nt);
    CHECK(column_rows == M + 16);
    for (int k = 0; k < 3; ++k) compare(k, job.Mm[k], tokens, 0, job.Mm[k]);
}

static void fallback(const AsIfQ4Packed *p, size_t r0, size_t r1) {
    column_rows = 0;
    memset(buf, 0xff, sizeof(buf));
    asif_q4_packed_gemm_range(W, p, X, buf[0] + 1, M, NB, B, r0, r1);
    CHECK(!column_rows);
    compare(0, M, B, r0, r1);
}

int main(void) {
    for (size_t i = 0; i < M * NB; ++i) {
        W[i].scale = ((int)(i % 17) - 8) * 0x1p-8f;
        for (int j = 0; j < 16; ++j) W[i].qs[j] = (uint8_t)(23 * i + 71 * j);
    }
    for (size_t i = 0; i < B * NB; ++i) {
        X[i].scale = 0x1p-4f;
        for (int j = 0; j < 32; ++j) {
            X[i].qs[j] = (int8_t)((int)((73 * i + 29 * j) & 255) - 128);
            X[i].sum_q += X[i].qs[j];
        }
    }
    /* Reuse the precision witness from q4_columns.c. Row M-1 fails
     * the weight guard. Row 0 of the 16-row matrix exercises the X guard. */
    W[0].scale = 0.0f;
    W[1] = (AsIfQ4Block){.scale = -1.0f, .qs = {1}};
    W[2] = (AsIfQ4Block){.scale = 1.0f, .qs = {1}};
    memcpy(W + (M - 1) * NB, W, NB * sizeof(*W));
    W[M * NB - 1].scale = 0x1.004p0f;
    for (int b = 1; b < NB; ++b) {
        X[b].scale = 1.0f;
        memset(X[b].qs, -127, 32);
        X[b].sum_q = -4064;
    }
    memcpy(X + (B - 1) * NB, X, NB * sizeof(*X));

    AsIfQ4Packed p[3];
    CHECK(asif_q4_pack(W, M, NB, p) == 0 && p->columns.panels && !p->panels16);
    CHECK(asif_q4_pack(W, 35, NB, p + 1) == 0 && !p[1].columns.panels && p[1].panels16);
    CHECK(asif_q4_pack(W, 16, NB, p + 2) == 0 && p[2].columns.panels && !p[2].panels16);
    CHECK(!p->columns.fma_safe && p[2].columns.fma_safe);
    CHECK(allocated == (M + 16) * NB * sizeof(*W));
    memset(buf, 0xff, sizeof(buf));
    asif_q4_q8_gemm_pool(NULL, W, p, X, buf[0] + 1, M, NB, 1);
    CHECK(column_rows == M && asif_f32_to_u32(buf[0][M]) == 0x41fd0000u);
    compare(0, M, 1, 0, M);
    for (int nt = 1; nt <= 16; ++nt) {
        sliced(p, 1, nt);
        sliced(p, B, nt);
    }
    X[B * NB - 1].scale = 0x1.004p0f;
    sliced(p, B, 3);
    CHECK(asif_f32_to_u32(buf[2][1 + (B - 1) * 16]) == 0x41fd0000u);
    fallback(p, 1, 48);
    fallback(p, 16, 63);
    fallback(p, 17, 17);
    fallback(NULL, 0, M);
    fallback(p + 1, 0, M); /* mismatched baseline dimensions */
    fallback(p + 2, 0, M); /* mismatched column dimensions */

    memset(buf, 0xff, sizeof(buf));
    size_t too_many_scores = SIZE_MAX / sizeof(float) / M + 1;
    size_t too_many_blocks = SIZE_MAX / sizeof(*X) / NB + 1;
    asif_q4_packed_gemm_range(W, p, X, buf[0] + 1, M, NB, SIZE_MAX, 0, M);
    asif_q4_packed_gemm_range(W, p, X, buf[0] + 1, M, NB, too_many_scores, 0, M);
    asif_q4_packed_gemm_range(W, p + 2, X, buf[0] + 1, 16, NB, too_many_blocks, 0, 16);
    asif_q4_packed_gemm_range(W, p, X, buf[0] + 1, M, NB, B, 0, M + 1);
    asif_q4_packed_gemm_range(W, NULL, X, buf[0] + 1, 35, SIZE_MAX, B, 0, 35);
    compare(0, M, 0, 0, M);
    for (int k = 0; k < 3; ++k) {
        asif_q4_packed_free(p + k);
        CHECK(!p[k].columns.panels && !p[k].panels16);
    }
    CHECK(asif_q4_pack(W, 7, NB, p) == 0 && !p->columns.panels && !p->panels16);
    asif_q4_packed_gemm_range(W, p, X, buf[0] + 1, 7, NB, B, 0, 7);
    compare(0, 7, B, 0, 7);
    asif_q4_packed_free(p);
    CHECK(asif_q4_pack(W, M, SIZE_MAX, p) != 0);
    CHECK(asif_q4_pack(W, 35, SIZE_MAX, p) != 0);
    fail_alloc = 1;
    CHECK(asif_q4_pack(W, M, NB, p) != 0 && !p->columns.panels && !p->panels16);
    asif_q4_packed_free(p);
    printf("Q4 layout %d passed column dispatch, sliced outputs and fallbacks.\n",
           ASIF_Q4_LAYOUT);
    return 0;
}
