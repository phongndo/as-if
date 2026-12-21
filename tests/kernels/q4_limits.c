/* Contraction and reassociation at attainable Q4 x Q8 limits.
 * Every weight scale fits binary16. The runtime quantizer creates every
 * Q8 block. Use binary32 RN-even, gradual underflow and -ffp-contract=off. */
#include "../../kernels/x86_64/llm_transformer.h"
#include "../../kernels/x86_64/q4_columns.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "q4_limits.c:%d failed %s\n", __LINE__, #x); exit(1); \
} } while (0)

static AsIfQ8Block quantize(const float input[32], float scale) {
    AsIfQ8Block x;
    asif_e8m0_quantize_q8(input, &x, 1);
    CHECK(x.scale == scale);
    int sum = 0;
    for (int i = 0; i < 32; ++i) {
        CHECK(x.qs[i] >= -127 && x.qs[i] * scale == input[i]);
        sum += x.qs[i];
    }
    CHECK(x.sum_q == sum);
    return x;
}

static AsIfQ8Block all_minus127(float scale) {
    float input[32];
    for (int i = 0; i < 32; ++i) input[i] = -127.0f * scale;
    return quantize(input, scale);
}

/* The constants below round the exact dyadic product before adding the
 * prefix for split, and round the exact sum once for fused. Check the
 * prefix and integer dot separately so both are reachable from a zero start. */
static void check_row(const AsIfQ4Block *w, const AsIfQ8Block *x, size_t n,
                      float prefix, int dot, uint32_t split, uint32_t fused) {
    CHECK(n == 1 || n == 2);
    CHECK(as_if_q4_q8_dot_scalar(w, x, n - 1) == prefix);
    AsIfQ4Block unit_w = w[n - 1];
    AsIfQ8Block unit_x = x[n - 1];
    unit_w.scale = unit_x.scale = 1.0f;
    CHECK(as_if_q4_q8_dot_scalar(&unit_w, &unit_x, 1) == (float)dot);
    float s = w[n - 1].scale * x[n - 1].scale;
    CHECK(asif_f32_to_u32(fmaf(s, (float)dot, prefix)) == fused);
    CHECK(asif_f32_to_u32(as_if_q4_q8_dot_scalar(w, x, n)) == split);
#if defined(__x86_64__) && defined(__AVX512VNNI__)
    AsIfQ4Block rows[16 * 2];
    for (size_t r = 0; r < 16; ++r) memcpy(rows + r * n, w, n * sizeof(*w));
    AsIfQ4Columns p;
    float y[16];
    CHECK(asif_q4_columns_pack(rows, 16, n, &p) == 0);
    for (int allow = 0; allow <= 1; ++allow) {
        CHECK(asif_q4_columns_range(&p, x, y, 1, 0, 16, allow) == 0);
        for (int r = 0; r < 16; ++r) CHECK(asif_f32_to_u32(y[r]) == split);
    }
    /* Bypass the guard only as a control for the actual SIMD instructions. */
    asif_q4_columns_run(&p, x, y, 1, 0, 16, 1);
    for (int r = 0; r < 16; ++r) CHECK(asif_f32_to_u32(y[r]) == fused);
    asif_q4_columns_free(&p);
#endif
}

static void first_inexact_dot(void) {
    /* 2047 * 8196 = 2^24 - 4. The next dot yields 2^24 + 2043,
     * a tie rounded up to 2^24 + 2044 before subtracting 2 * 1024.
     * The even dot 8198 again has an exact product. */
    AsIfQ4Block w[2] = {{.scale = -1.0f}, {.scale = 2047.0f / 1024}};
    memset(w[0].qs, 0x88, 16);
    w[0].qs[0] = 0x8a;  /* 2 * 1, with a zero weight on the scale setter */
    memset(w[1].qs, 0x88, 16);
    memset(w[1].qs, 0x80, 8);
    w[1].qs[8] = 0x87;  /* 8 * (-8) * (-127) + (-1) * input[8] */
    float input[32] = {1, 64};
    AsIfQ8Block x[2];
    x[0] = quantize(input, 1.0f);
    for (int i = 0; i < 8; ++i) input[i] = -127;
    input[8] = -68;
    x[1] = quantize(input, 1.0f);
    check_row(w, x, 2, -2, 8196, 0x467ff7fc, 0x467ff7fc);
    input[8] = -69;
    x[1] = quantize(input, 1.0f);
    check_row(w, x, 2, -2, 8197, 0x467ffffc, 0x467ffffb);
    input[8] = -70;
    x[1] = quantize(input, 1.0f);
    check_row(w, x, 2, -2, 8198, 0x468003fd, 0x468003fd);
}

static void largest_odd_dot(void) {
    /* An odd sum needs an odd term, bounded by 7 * 127. One -7 and
     * 31 copies of -8 attain 32385. Of odd coefficients, 517 is the
     * last with 32385 * m < 2^24. Also replay QuantScale.precision_witness. */
    AsIfQ8Block x[2];
    x[0] = x[1] = all_minus127(1.0f);
    AsIfQ4Block w[2] = {{.scale = -1.0f}, {.scale = 517.0f / 512}};
    w[0].qs[0] = w[1].qs[0] = 1;
    check_row(w, x, 2, -32385, 32385, 0x439e2140, 0x439e2140);
    w[1].scale = 519.0f / 512;
    check_row(w, x, 2, -32385, 32385, 0x43dd6200, 0x43dd61c0);
    w[1].scale = 1025.0f / 1024;
    check_row(w, x, 2, -32385, 32385, 0x41fd0000, 0x41fd0200);
}

static void overflow(void) {
    /* At the maximum dot 32512 and sx = 2^112, sw = 2 stays finite.
     * The product for sw = m/512 is (127 * m) * 2^111. The last
     * safe binary16 coefficient is 1032, the last BF16 one is also
     * 1032, and their respective successors are 1033 and 1040. */
    AsIfQ8Block x[2];
    x[0] = x[1] = all_minus127(0x1p112f);
    AsIfQ4Block w[2] = {{.scale = -1.0f}, {.scale = 2.0f}};
    check_row(w, x, 2, -0x1.fcp126f, 32512, 0x7efe0000, 0x7efe0000);
    w[1].scale = 1032.0f / 512;
    check_row(w, x, 2, -0x1.fcp126f, 32512, 0x7f00fc00, 0x7f00fc00);
    w[1].scale = 1033.0f / 512;
    check_row(w, x, 2, -0x1.fcp126f, 32512, 0x7f800000, 0x7f013b80);
    w[1].scale = 130.0f / 64;
    check_row(w, x, 2, -0x1.fcp126f, 32512, 0x7f800000, 0x7f02f800);
    w[1].scale = 130.0f / 128;
    x[1] = all_minus127(0x1p113f);
    check_row(w, x, 2, -0x1.fcp126f, 32512, 0x7f800000, 0x7f02f800);
}

static void underflow(void) {
    /* 2^-24 * 2^-126 is exactly half a binary32 subnormal unit.
     * Moving the factor 2 inside the first multiplication loses the tie. */
    float input[32] = {0x1p-126f};
    AsIfQ8Block x = quantize(input, 0x1p-126f);
    AsIfQ4Block w = {.scale = 0x1p-24f, .qs = {0x0a}};
    check_row(&w, &x, 1, 0, 2, 0, 0);
    CHECK(asif_f32_to_u32(w.scale * (x.scale * 2.0f)) == 1);
}

int main(void) {
    first_inexact_dot();
    largest_odd_dot();
    overflow();
    underflow();
#if defined(__x86_64__) && defined(__AVX512VNNI__)
    puts("Q4 limits matched twelve runtime-quantized rows with VNNI and forced FMA.");
#else
    puts("Q4 limits matched twelve runtime-quantized rows in scalar code.");
#endif
    return 0;
}
