/* Fixed-input correctness checks for docs/frontiers.md. Binary32 rounds to
 * nearest even after each operation. The tests exercise one local process. */
#include "../../kernels/x86_64/llm_frontiers.h"
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    return x ^ (x >> 16);
}

static uint32_t bits(float value) {
    uint32_t word;
    memcpy(&word, &value, sizeof(word));
    return word;
}

static void check_word(const char *test, size_t index, uint32_t got, uint32_t expected) {
    if (got != expected) {
        fprintf(stderr, "%s[%zu] got %08" PRIx32 ", expected %08" PRIx32 "\n",
                test, index, got, expected);
        exit(EXIT_FAILURE);
    }
}

/* Decode a nibble in half units from its fields, independently of the
 * scalar and SIMD lookup tables. The fixture uses only normal scales. */
static int e2m1_twice(unsigned code) {
    unsigned exponent = (code >> 1) & 3u;
    int fraction = code & 1u;
    int magnitude = exponent ? (2 + fraction) << (exponent - 1) : fraction;
    return code & 8u ? -magnitude : magnitude;
}

static float mxfp4_reference(const AsIfMxfp4Block *w, const AsIfMxfp4Block *x, size_t n) {
    float sum = 0;
    for (size_t b = 0; b < n; b++) {
        int dot = 0;
        for (int i = 0; i < 32; i++) {
            int shift = i < 16 ? 0 : 4;
            dot += e2m1_twice(w[b].qs[i % 16] >> shift) *
                   e2m1_twice(x[b].qs[i % 16] >> shift);
        }
        /* Remove both exponent biases and both factors of two. */
        sum += ldexpf((float)dot, w[b].e8m0 + x[b].e8m0 - 256);
    }
    return sum;
}

static void check_mxfp4(void) {
    enum { ROWS = 1024, BLOCKS = 32 };
    AsIfMxfp4Block w[BLOCKS], x[BLOCKS];
    for (uint32_t b = 0; b < BLOCKS; b++) {
        x[b].e8m0 = 123 + hash32(b * 43 + 99) % 8;
        for (uint32_t j = 0; j < 16; j++)
            x[b].qs[j] = (uint8_t)hash32(b * 53 + j + 23);
    }
    for (uint32_t row = 0; row < ROWS; row++) {
        for (uint32_t b = 0; b < BLOCKS; b++) {
            uint32_t i = row * BLOCKS + b;
            w[b].e8m0 = 122 + hash32(i * 19 + 7) % 10;
            for (uint32_t j = 0; j < 16; j++)
                w[b].qs[j] = (uint8_t)hash32(i * 31 + j + 11);
        }
        uint32_t expected = bits(mxfp4_reference(w, x, BLOCKS));
        check_word("MXFP4 scalar", row, bits(asif_mxfp4_dot_scalar(w, x, BLOCKS)), expected);
        check_word("MXFP4 fast", row, bits(asif_mxfp4_dot_fast(w, x, BLOCKS)), expected);
    }
    puts("MXFP4 scalar and fast paths matched field decoding on 1024 rows");
}

/* E4M3 with both NaN codes mapped to zero by the integer model. */
static double e4m3_value(uint8_t code) {
    unsigned magnitude = code & 127u;
    if (magnitude == 127) return 0;
    int e = magnitude >> 3;
    double value = e ? ldexp(1.0 + (magnitude & 7u) / 8.0, e - 7) : magnitude / 512.0;
    return code & 128u ? -value : value;
}

static void check_e4m3(void) {
    for (unsigned i = 0; i < 256; i++) {
        int32_t expected = (int32_t)(512 * e4m3_value(i));
        check_word("E4M3 decoder", i, asif_e4m3_to_int512(i), expected);
    }

    enum { N = 4096 };
    uint8_t w[N], x[N], wr[N], xr[N];
    for (uint32_t i = 0; i < N; i++) {
        w[i] = (hash32(i * 73 + 1) & 0x7e) | ((hash32(i * 13) & 1) << 7);
        x[i] = (hash32(i * 97 + 2) & 0x7e) | ((hash32(i * 17) & 1) << 7);
        wr[N - 1 - i] = w[i];
        xr[N - 1 - i] = x[i];
    }
    /* All partial sums in units of 2^-18 fit in binary64 exactly because
     * 4096 * (448 * 512)^2 < 2^48. The binary32 folds round at each add. */
    double exact = 0;
    float forward = 0, reverse = 0;
    for (size_t i = 0; i < N; i++) {
        double product = e4m3_value(w[i]) * e4m3_value(x[i]);
        exact += product;
        forward += (float)product;
        reverse += (float)(e4m3_value(wr[i]) * e4m3_value(xr[i]));
    }
    uint32_t expected = bits((float)exact);
    check_word("E4M3 reference", N, expected, 0x488d1106);
    check_word("E4M3 forward", N, bits(asif_e4m3_dot_exact(w, x, N)), expected);
    check_word("E4M3 reverse", N, bits(asif_e4m3_dot_exact(wr, xr, N)), expected);
    check_word("binary32 forward", N, bits(forward), 0x488d1106);
    check_word("binary32 reverse", N, bits(reverse), 0x488d110c);
    puts("E4M3 checked all 256 codes and both orders of a 4096-term dot");
}

/* Rank each expert directly. No insertion, truncation or shard merge is
 * shared with either path under test. All fixture scores are finite. */
static void check_ranks(const float *scores, size_t n, size_t k) {
    AsIfExpert seq[8], merged[8];
    memset(seq, 0xff, sizeof(seq));
    memset(merged, 0xff, sizeof(merged));
    asif_moe_topk_seq(scores, n, k, seq);
    asif_moe_topk_sharded4(scores, n, k, merged);
    for (size_t i = 0; i < n; i++) {
        size_t rank = 0;
        for (size_t j = 0; j < n; j++)
            if (scores[j] > scores[i] || (scores[j] == scores[i] && j < i))
                rank++;
        if (rank >= k) continue;
        check_word("Top-K scan ID", rank, seq[rank].idx, i);
        check_word("Top-K merge ID", rank, merged[rank].idx, i);
        check_word("Top-K scan score", rank, bits(seq[rank].score), bits(scores[i]));
        check_word("Top-K merge score", rank, bits(merged[rank].score), bits(scores[i]));
    }
}

static void check_topk(void) {
    float scores[256];
    for (uint32_t i = 0; i < 256; i++)
        scores[i] = (float)((int)(hash32(i * 41 + 5) % 12) - 4);
    check_ranks(scores, 256, 8);

    /* Unequal shard sizes, all ties across five positions, both zero signs. */
    for (int row = 0; row < 243; row++) {
        int digits = row;
        for (int i = 0; i < 5; i++, digits /= 3) {
            scores[i] = (float)(digits % 3 - 1);
            if (scores[i] == 0 && i % 2) scores[i] = -0.0f;
        }
        for (size_t k = 1; k <= 5; k++)
            check_ranks(scores, 5, k);
    }
    puts("Top-K scan and reverse shard merge matched direct ranks on 256 experts"
         " and all 243 five-expert ternary rows");
}

enum { PARAMETERS = 1024, WORKERS = 8 };

/* Nearest-even conversion by truncation and a tie test. For this fixture
 * the absolute sum of scaled magnitudes is below 8 * 2^24. */
static int64_t fixed_reference(float g) {
    double x = ldexp(fabs((double)g), 24);
    int64_t units = (int64_t)x;
    double fraction = x - units;
    if (fraction > 0.5 || (fraction == 0.5 && (units & 1))) units++;
    return g < 0 ? -units : units;
}

static void check_gradients(float *forward, float *reverse) {
    size_t differences = 0;
    for (uint32_t i = 0; i < PARAMETERS; i++) {
        float g[WORKERS];
        int64_t tree[WORKERS], expected = 0;
        for (uint32_t w = 0; w < WORKERS; w++) {
            int sample = (int)(hash32(w * 1009 + i * 37) & 65535) - 32768;
            g[w] = (float)sample * 1e-5f;
            int64_t units = fixed_reference(g[w]);
            tree[w] = asif_grad_to_fixed(g[w]);
            if (tree[w] != units) {
                fprintf(stderr, "gradient conversion failed at worker %u, entry %u\n", w, i);
                exit(EXIT_FAILURE);
            }
            expected += units;
        }
        int64_t a = 0, b = 0;
        float f = 0, r = 0;
        for (int w = 0; w < WORKERS; w++) {
            a += tree[w];
            b += tree[WORKERS - 1 - w];
            f += g[w];
            r += g[WORKERS - 1 - w];
        }
        for (int span = 1; span < WORKERS; span *= 2)
            for (int j = 0; j < WORKERS; j += 2 * span)
                tree[j] += tree[j + span];
        if (a != expected || b != expected || tree[0] != expected) {
            fprintf(stderr, "fixed-point sum failed at entry %u\n", i);
            exit(EXIT_FAILURE);
        }
        forward[i] = asif_fixed_to_grad(a);
        reverse[i] = asif_fixed_to_grad(b);
        uint32_t ref = bits(ldexpf((float)expected, -24));
        check_word("gradient forward", i, bits(forward[i]), ref);
        check_word("gradient reverse", i, bits(reverse[i]), ref);
        differences += bits(f) != bits(r);
    }
    if (differences != 619) {
        fprintf(stderr, "binary32 order changed %zu gradients, expected 619\n", differences);
        exit(EXIT_FAILURE);
    }
    puts("Gradient sums matched in three fixed-point orders"
         " and differed at 619 of 1024 entries in binary32");
}

typedef struct {
    float theta[PARAMETERS], m[PARAMETERS], v[PARAMETERS];
    float b1_power, b2_power;
} AdamState;

static void advance(AdamState *s, const float *g, int steps) {
    for (int step = 0; step < steps; step++) {
        s->b1_power *= 0.9f;
        s->b2_power *= 0.999f;
        float c1 = 1.0f / (1.0f - s->b1_power);
        float c2 = 1.0f / (1.0f - s->b2_power);
        for (int i = 0; i < PARAMETERS; i++)
            asif_adamw_step(&s->theta[i], &s->m[i], &s->v[i], g[i],
                            1e-3f, 0.9f, 0.999f, c1, c2, 1e-8f, 0.99999f);
    }
}

/* FNV-1a over binary32 words, one XOR and multiply per parameter. */
static uint64_t fingerprint(const float *values) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (int i = 0; i < PARAMETERS; i++)
        h = (h ^ bits(values[i])) * UINT64_C(1099511628211);
    return h;
}

static void check_optimizer(const float *forward, const float *reverse) {
    AdamState initial = {.b1_power = 1, .b2_power = 1};
    for (int i = 0; i < PARAMETERS; i++)
        initial.theta[i] = (float)(i - 512) * 1e-3f;
    AdamState continuous = initial, saved = initial;
    advance(&continuous, forward, 16);
    advance(&saved, reverse, 8);
    AdamState resumed = saved;
    advance(&resumed, reverse, 8);

    /* Independently computed with rational operations, rounding after each
     * binary32 operation and comparing squares at adjacent root midpoints.
     * The final theta fingerprint also appears in tests/colab/evidence/t4-pilot.txt. */
    if (fingerprint(saved.theta) != UINT64_C(0x637d024c332f9f5d) ||
        fingerprint(saved.m) != UINT64_C(0x85a1e16b120a71a8) ||
        fingerprint(saved.v) != UINT64_C(0xc268794a9bb1e6ee) ||
        fingerprint(continuous.theta) != UINT64_C(0xae5ca3912830072f) ||
        fingerprint(continuous.m) != UINT64_C(0x65a24f91eee85b98) ||
        fingerprint(continuous.v) != UINT64_C(0x8a5266090e1240bf)) {
        fprintf(stderr, "AdamW state fingerprint mismatch\n");
        exit(EXIT_FAILURE);
    }
    for (size_t i = 0; i < PARAMETERS; i++) {
        check_word("AdamW theta", i, bits(resumed.theta[i]), bits(continuous.theta[i]));
        check_word("AdamW m", i, bits(resumed.m[i]), bits(continuous.m[i]));
        check_word("AdamW v", i, bits(resumed.v[i]), bits(continuous.v[i]));
    }
    check_word("AdamW beta1", 16, bits(resumed.b1_power), bits(continuous.b1_power));
    check_word("AdamW beta2", 16, bits(resumed.b2_power), bits(continuous.b2_power));
    puts("AdamW state matched fingerprints at steps 8 and 16 and resumed from a copy");
}

int main(void) {
    float forward[PARAMETERS], reverse[PARAMETERS];
    check_mxfp4();
    check_e4m3();
    check_topk();
    check_gradients(forward, reverse);
    check_optimizer(forward, reverse);
    return 0;
}
