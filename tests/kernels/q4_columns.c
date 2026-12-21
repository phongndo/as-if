#define _POSIX_C_SOURCE 200809L
/* Functional test only. Run with native AVX-512 VNNI, RN-even, gradual
 * underflow, -fno-fast-math and -ffp-contract=off. No model required. */
#include "../../kernels/x86_64/q4_columns.h"
#include "../../kernels/x86_64/llm_quantgemm.h"
#include <math.h>
#include <stdio.h>

#if !defined(__AVX512VNNI__) || !defined(__AVX512VL__)
#error "The column kernel and the independent packed reference require AVX-512 VNNI and VL"
#endif

#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "q4_columns.c:%d failed %s\n", __LINE__, #x); exit(1); \
} } while (0)

static uint32_t bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static uint32_t random_word(void) {
    static uint32_t state = 0x27182818u;
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static size_t tested_words;

/* Test full and sliced outputs, including a misaligned base and untouched
 * neighbors. The old panel and scalar references have independent indexing. */
static void compare(const AsIfQ4Block *W, const AsIfQ8Block *X,
                    size_t M, size_t nb, size_t B, int w_safe, int x_safe) {
    AsIfQ4Columns p;
    AsIfQ4Packed old;
    CHECK(asif_q4_columns_pack(W, M, nb, &p) == 0);
    CHECK(asif_q4_pack(W, M, nb, &old) == 0 && old.panels16);
    CHECK(p.M == M && p.nb == nb && p.fma_safe == w_safe);
    CHECK(asif_q4_columns_scales_ok(X, B * nb) == x_safe);
    CHECK((uintptr_t)p.panels % 64 == 0);
    for (size_t m = 0; m < M; ++m)
        for (size_t b = 0; b < nb; ++b) {
            const AsIfQ4ColumnBlock *blk = p.panels + m / 16 * nb + b;
            const AsIfQ4Block *row = W + m * nb + b;
            CHECK(bits(blk->scales[m % 16]) == bits(row->scale));
            for (size_t g = 0; g < 4; ++g)
                CHECK(!memcmp(blk->qs[g][m % 16], row->qs + 4 * g, 4));
        }

    size_t count = M * B;
    float *ref = malloc(count * sizeof(float));
    float *buffer = malloc((count + 2) * sizeof(float));
    CHECK(ref && buffer);
    memset(ref, 0xff, count * sizeof(float));
    asif_q4_packed_gemm_range(W, &old, X, ref, M, nb, B, 0, M);
    for (size_t t = 0; t < B; ++t)
        for (size_t m = 0; m < M; ++m) {
            float x = as_if_q4_q8_dot_scalar(W + m * nb, X + t * nb, nb);
            CHECK(bits(ref[t * M + m]) == bits(x));
        }
    for (int allow = 0; allow <= 1; ++allow) {
        for (int slice = 0; slice <= (M >= 48); ++slice) {
            size_t r0 = slice ? 16 : 0, r1 = slice ? M - 16 : M;
            memset(buffer, 0xff, (count + 2) * sizeof(float));
            float *got = buffer + 1;
            CHECK(asif_q4_columns_range(&p, X, got, B, r0, r1, allow) == 0);
            CHECK(bits(buffer[0]) == UINT32_MAX && bits(buffer[count + 1]) == UINT32_MAX);
            for (size_t i = 0; i < count; ++i) {
                size_t r = i % M;
                uint32_t want = r < r0 || r >= r1 ? UINT32_MAX : bits(ref[i]);
                if (bits(got[i]) != want) {
                    fprintf(stderr, "M=%zu nb=%zu B=%zu allow=%d slice=%d token=%zu "
                            "row=%zu want=%08x got=%08x\n",
                            M, nb, B, allow, slice, i / M, r, want, bits(got[i]));
                    exit(1);
                }
            }
            tested_words += B * (r1 - r0);
        }
    }
    free(buffer);
    free(ref);
    asif_q4_packed_free(&old);
    asif_q4_columns_free(&p);
    CHECK(!p.panels && !p.fma_safe);
}

/* A bad scale at the very end of either matrix invalidates fusion. */
static void matrix(size_t M, size_t nb, size_t B, int bad) {
    AsIfQ4Block *W = malloc(M * nb * sizeof(*W));
    AsIfQ8Block *X = malloc(B * nb * sizeof(*X));
    CHECK(W && X);
    static const float scales[] = {0.0f, -0.0f, 0x1p-133f, -0x1p-126f,
                                   -1.15625f, 0x1.fep0f, -0x1.fep0f, 0x1p-9f};
    for (size_t i = 0; i < M * nb; ++i) {
        float v = ((int)(random_word() & 255u) - 128) * 0x1p-8f;
        W[i].scale = i < 8 ? scales[i] : v;
        for (int j = 0; j < 16; ++j) W[i].qs[j] = (uint8_t)random_word();
    }
    for (size_t i = 0; i < B * nb; ++i) {
        static const float powers[] = {0x1p-8f, 0x1p-149f, 0x1p-127f, 0x1p-126f,
                                        0x1p-17f, 0.0f, -0.0f, 0x1p7f};
        X[i].scale = powers[i % 8];
        X[i].sum_q = 0;
        for (int j = 0; j < 32; ++j) {
            X[i].qs[j] = (int8_t)((int)(random_word() & 255u) - 128);
            X[i].sum_q += X[i].qs[j];
        }
    }
    if (bad & 1) W[M * nb - 1].scale = -0x1.002p-4f;
    if (bad & 2) X[B * nb - 1].scale = 0x1.01p-5f;
    compare(W, X, M, nb, B, !(bad & 1), !(bad & 2));
    free(W);
    free(X);
}

/* Two products suffice to distinguish unconditional fusion from the
 * separately rounded recurrence. For overflow, cancellation in the
 * fused case would leave a finite score. */
static void witness(int overflow, int bad_weight) {
    AsIfQ4Block W[16 * 2] = {0};
    AsIfQ8Block X[15 * 2] = {0};
    float a = overflow ? 0x1p112f : 1.0f;
    /* 1 + 2^-10 fits binary16 but exceeds BF16 precision. */
    float multiplier = overflow ? 2.0f : 0x1.004p0f;
    for (int b = 0; b < 2; ++b) {
        X[b].scale = b && !bad_weight ? a * multiplier : a;
        if (overflow) {
            memset(X[b].qs, -128, 32);
            X[b].sum_q = -4096;
        } else {
            memset(X[b].qs, -127, 32);
            X[b].sum_q = -4064;
        }
        for (int r = 0; r < 16; ++r) {
            if (!overflow) W[r * 2 + b].qs[0] = 1; /* one -7 among 31 copies of -8 */
            W[r * 2 + b].scale = !b ? -1.0f : bad_weight ? multiplier : 1.0f;
        }
    }
    float d = overflow ? 32768.0f : 32385.0f;
    float separate = as_if_q4_q8_dot_scalar(W, X, 2);
    float fused = fmaf(W[1].scale * X[1].scale, d, -a * d);
    CHECK(bits(separate) == (overflow ? 0x7f800000u : 0x41fd0000u));
    CHECK(bits(fused) == (overflow ? 0x7f000000u : 0x41fd0200u));
    compare(W, X, 16, 2, 1, !bad_weight, bad_weight);
    for (int t = 1; t < 15; ++t) memcpy(X + 2 * t, X, 2 * sizeof(*X));
    compare(W, X, 16, 2, 15, !bad_weight, bad_weight);
}

static void bounds(void) {
    AsIfQ4Block W[16] = {0};
    AsIfQ8Block X = {.scale = 0x1p112f, .sum_q = -4096};
    memset(X.qs, -128, 32);
    for (int i = 0; i < 16; ++i) W[i].scale = (i & 1) ? -0x1.fep0f : 0x1.fep0f;
    compare(W, &X, 16, 1, 1, 1, 1);
    CHECK(as_if_q4_q8_dot_scalar(W, &X, 1) == 0x1.fep127f);
    /* The scale product rounds to zero before multiplying by the dot. */
    X.scale = 0x1p-17f;
    W[0].scale = 0x1p-133f;
    CHECK(bits(as_if_q4_q8_dot_scalar(W, &X, 1)) == 0);
    compare(W, &X, 16, 1, 1, 1, 1);

    AsIfQ4Columns p;
    CHECK(asif_q4_columns_pack(W, 15, 1, &p) != 0 && !p.panels);
    CHECK(asif_q4_columns_pack(W, 16, SIZE_MAX, &p) != 0 && !p.panels);
    CHECK(asif_q4_columns_pack(W, 16, 0, &p) != 0 && !p.panels);
    CHECK(asif_q4_columns_pack(W, 16, 1, &p) == 0);
    float out[16] = {42};
    CHECK(asif_q4_columns_range(&p, &X, out, 1, 0, 0, 1) == 0);
    CHECK(asif_q4_columns_range(&p, &X, out, 1, 0, 15, 1) != 0);
    CHECK(asif_q4_columns_range(&p, &X, out, 1, 16, 0, 1) != 0);
    CHECK(asif_q4_columns_range(&p, &X, out, 1, 0, 32, 1) != 0);
    CHECK(asif_q4_columns_range(&p, &X, out, SIZE_MAX, 0, 16, 1) != 0);
    CHECK(out[0] == 42);
    asif_q4_columns_free(&p);

    for (int e = -149; e <= 127; ++e) {
        X.scale = ldexpf(1.0f, e);
        CHECK(asif_q4_columns_scales_ok(&X, 1) == (e <= 112));
        X.scale = -X.scale;
        CHECK(!asif_q4_columns_scales_ok(&X, 1));
    }
    const float outside[] = {0x1.8p-148f, INFINITY, NAN};
    for (size_t i = 0; i < sizeof(outside) / sizeof(*outside); ++i) {
        X.scale = outside[i];
        CHECK(!asif_q4_columns_scales_ok(&X, 1));
        W[0].scale = outside[i];
        CHECK(asif_q4_columns_pack(W, 16, 1, &p) == 0 && !p.fma_safe);
        asif_q4_columns_free(&p);
    }
}

int main(void) {
    bounds();
    for (int n = 0; n < 4; ++n) witness(n / 2, n % 2);
    for (int n = 1; n <= 17; ++n) {
        matrix(48, 3, n, 0);
        matrix(48, 17, n, n % 3 + 1);
    }
    matrix(192, 18, 7, 0);
    matrix(576, 18, 41, 0);
    matrix(576, 48, 1, 0);
    matrix(1536, 18, 16, 0);
    printf("Q4 columns matched scalar and packed references across %zu output words. "
           "Four unsafe FMA witnesses rejected.\n", tested_words);
    return 0;
}
