/* Execute the RVV and NEON leaves and compare each output word with scalar C.
 *
 * The Lean equivalence theorems trust hand-written instruction semantics.
 * The scalar references below are written from the documented formulas, not
 * from the Lean models, so a transcription error in either shows up here.
 * NaN results compare by class. Payloads and signs differ between ISAs. */
#include "report.h"
#pragma STDC FP_CONTRACT OFF

#define FMA __builtin_fmaf
#define SQRT __builtin_sqrtf
/* v holds one lane of every array argument in ABI order, f the scalars. */
typedef void reference(float *v, const float *f);
typedef void leaf(long, long, long, long, long, long, long, float, float, float, float);

static void two_sum(float a, float b, float *s, float *e) {
    float h = a + b, t = h - a;
    *e = (a - (h - t)) + (b - t);
    *s = h;
}
#define R(name, ...) \
    static void ref_##name(float *v, const float *f) { (void)f; __VA_ARGS__ }
R(adamw_moments, float g = v[2]; v[0] = f[0] * v[0] + f[1] * g; v[1] = f[2] * v[1] + f[3] * (g * g);)
R(adamw_weight_update, v[0] = f[0] * v[0] - f[1] * v[1];)
R(attn_score_shift, v[0] = f[0] * v[1] - f[1];)
R(axpby, v[0] = f[0] * v[1] + f[1] * v[2];)
R(ce_bwd, v[0] = (v[1] - v[2]) * f[0];)
R(cfg_lerp, v[0] = v[1] + f[0] * (v[2] - v[1]);)
R(cmul_conj, float a = v[0], b = v[1]; v[0] = a * v[2] + b * v[3]; v[1] = b * v[2] - a * v[3];)
R(comp_sgd, two_sum(v[0], f[0] * v[2] + v[1], v, v + 1);)
R(df_add, float s, e; two_sum(v[0], v[2], &s, &e); e += v[1] + v[3]; v[0] = s + e; v[1] = e - (v[0] - s);)
R(df_mul, float p = v[0] * v[2]; float e = FMA(v[1], v[2], FMA(v[0], v[3], FMA(v[0], v[2], -p)));
  v[0] = p + e; v[1] = e - (v[0] - p);)
R(df_div, float q = v[0] / v[2]; float r = FMA(-q, v[3], FMA(-q, v[2], v[0]) + v[1]) / v[2];
  v[0] = q + r; v[1] = r - (v[0] - q);)
R(df_sqrt, float h = SQRT(v[0]); float r = (FMA(-h, h, v[0]) + v[1]) / (h + h); v[0] = h + r; v[1] = r - (v[0] - h);)
R(df_rsqrt, float h = SQRT(v[0]); float l = (FMA(-h, h, v[0]) + v[1]) / (h + h);
  float q = f[0] / h; float r = FMA(-q, l, FMA(-q, h, f[0])) / h; v[0] = q + r; v[1] = r - (v[0] - q);)
R(eft_comp_fma, float p = v[2] * v[3]; float d = FMA(v[2], v[3], -p); float s, e; two_sum(v[0], p, &s, &e);
  v[0] = s; v[1] = v[1] + (d + e);)
R(dot2, float t[4] = {v[2], v[3], v[0], v[1]}; ref_eft_comp_fma(t, f); v[2] = t[0]; v[3] = t[1];)
R(eft_twoprod, v[0] = v[2] * v[3]; v[1] = FMA(v[2], v[3], -v[0]);)
R(eft_twosum, two_sum(v[2], v[3], v, v + 1);)
R(fft_bfly, float r = v[2] * v[4] - v[3] * v[5]; float i = v[2] * v[5] + v[3] * v[4];
  v[2] = v[0] - r; v[3] = v[1] - i; v[0] = v[0] + r; v[1] = v[1] + i;)
R(flash_attn_vacc, v[0] = f[0] * v[0] + f[1] * v[1];)
R(flash_bwd_ds, v[0] = v[1] * (v[2] - f[0]);)
R(ln_affine, v[0] = (v[1] - f[0]) * f[1] * v[2] + v[3];)
R(layernorm_bwd, v[0] = ((v[1] - f[0]) - v[2] * f[1]) * f[2];)
R(layernorm_sum, v[0] = v[0] + v[1];)
R(layernorm_var, float d = v[1] - f[0]; v[0] = FMA(d, d, v[0]);)
R(lora_merge, v[0] = v[1] + f[0] * v[2];)
R(moe_top2_merge, v[0] = f[0] * v[1] + f[1] * v[2];)
R(momentum_sgd, float u = f[0] * v[3] + v[4]; v[0] = v[2] - f[1] * u; v[1] = u;)
R(mse_sq, float d = v[1] - v[2]; v[0] = d * d;)
R(online_rescale, v[0] = v[0] * f[0] + v[1];)
R(power_spec, v[0] = v[1] * v[1] + v[2] * v[2];)
R(res_add_scale, v[1] = v[1] + v[2]; v[0] = v[1] * f[0];)
R(rmsnorm_bwd, v[0] = (v[1] * v[2] - v[3] * f[0]) * f[1];)
R(rmsnorm_sq, v[0] = FMA(v[1], v[1], v[0]);)
R(rmsnorm_scale, v[0] = v[1] * f[0] * v[2];)
R(rope, float a = v[0], b = v[1]; v[0] = a * v[2] - b * v[3]; v[1] = a * v[3] + b * v[2];)
R(swiglu_bwd, v[0] = v[2] * v[4]; v[1] = v[2] * v[3];)
R(swiglu_res, v[0] = v[0] + v[1] * v[2];)
R(trsm_update, v[0] = v[0] - f[0] * v[1];)

/* name, array arguments, whether successive NEON blocks share one state */
#define LEAVES(X) \
    X(adamw_moments, 3, 0) X(adamw_weight_update, 2, 0) X(attn_score_shift, 2, 0) X(axpby, 3, 0) \
    X(ce_bwd, 3, 0) X(cfg_lerp, 3, 0) X(cmul_conj, 4, 0) X(comp_sgd, 3, 0) X(df_add, 4, 0) \
    X(df_mul, 4, 0) X(df_div, 4, 0) X(df_sqrt, 2, 0) X(df_rsqrt, 2, 0) X(eft_comp_fma, 4, 0) \
    X(eft_twoprod, 4, 0) X(eft_twosum, 4, 0) X(fft_bfly, 6, 0) X(flash_attn_vacc, 2, 0) \
    X(flash_bwd_ds, 3, 0) X(ln_affine, 4, 0) X(layernorm_bwd, 3, 0) X(layernorm_sum, 2, 1) \
    X(layernorm_var, 2, 1) X(lora_merge, 3, 0) X(moe_top2_merge, 3, 0) X(momentum_sgd, 5, 0) \
    X(mse_sq, 3, 0) X(online_rescale, 2, 0) X(power_spec, 3, 0) X(res_add_scale, 3, 0) \
    X(rmsnorm_bwd, 4, 0) X(rmsnorm_sq, 2, 1) X(rmsnorm_scale, 3, 0) X(rope, 4, 0) \
    X(swiglu_bwd, 5, 0) X(swiglu_res, 3, 0) X(trsm_update, 2, 0) X(dot2, 4, 1)

#ifdef __aarch64__
#define NAME(n) as_if_##n##_neon_loop
#else
#define NAME(n) as_if_##n##_rvv_step
#define as_if_dot2_rvv_step as_if_rvv_dot2_step
#endif
#define DECLARE(n, arrays, state) extern leaf NAME(n);
LEAVES(DECLARE)
static const struct {
    const char *name;
    leaf *run;
    reference *ref;
    int arrays, state;
} table[] = {
#define ROW(n, arrays, state) {#n, NAME(n), ref_##n, arrays, state},
    LEAVES(ROW)};

static uint64_t seed;
static uint32_t next(void) {
    seed = seed * 6364136223846793005u + 1442695040888963407u;
    return (uint32_t)(seed >> 32);
}
/* Mostly ordinary magnitudes, so sums cancel and round, plus raw words and
 * the edges of the format. Vector leaves can treat lanes differently, so
 * every lane gets its own draw. */
static float draw(void) {
    static const uint32_t edge[] = {0,          1,          0x007fffff, 0x00800000, 0x33800000, 0x3f7fffff,
                                    0x3f800000, 0x3f800001, 0x4b800000, 0x7f7fffff, 0x7f800000, 0x7fc01234};
    uint32_t w = next(), k = next() & 15;
    if (k == 0) return value(w);
    if (k == 1) return value(edge[(w & 0xffff) % 12] | (w & 0x80000000));
    return value((w & 0x807fffff) | (120 + (next() & 15)) << 23);
}
static int differs(float x, float y) {
    return (x != x) != (y != y) || (x == x && bits(x) != bits(y));
}
static void text(const char *s) {
    int n = 0;
    while (s[n]) n++;
    emit(s, n);
}

enum { LANES = 24, ROWS = 512, NORM_ROWS = 8 * ROWS, NORM_LANES = 33 };
#ifndef __aarch64__
/* The mask check below observes only the prefix the leaf says it wrote.
 * Report every returned length for a separate check against the CPU policy. */
static char lengths[NORM_ROWS * 2];
#endif
static float got[6][LANES], want[6][LANES];

static long call(leaf *run, int arrays, long at, long count, const float *f) {
    long a[7] = {0};
    for (int j = 0; j < arrays; j++) a[j] = (long)(got[j] + at);
#ifdef __aarch64__
    a[arrays] = count / 4;
    run(a[0], a[1], a[2], a[3], a[4], a[5], a[6], f[0], f[1], f[2], f[3]);
    return count;
#else
    a[arrays] = count;
    run(a[0], a[1], a[2], a[3], a[4], a[5], a[6], f[0], f[1], f[2], f[3]);
    /* These leaves process one strip without returning its length. Request
     * the policy choice separately, after the leaf has set its own vtype. */
    if (!count) return 0;
    long vl;
    asm volatile("vsetvli %0, %1, e32, m1, ta, ma" : "=r"(vl) : "r"(count) : "vl", "vtype");
    return vl;
#endif
}

static uint64_t check(int k) {
    uint64_t wrong = 0;
    seed = 0x9e3779b97f4a7c15u + (uint64_t)k;
    for (int row = 0; row < ROWS; row++) {
        float f[4];
        for (int j = 0; j < 4; j++) f[j] = draw();
        for (int j = 0; j < 6; j++)
            for (int i = 0; i < LANES; i++) got[j][i] = want[j][i] = draw();
        /* Leave the end of each array as a canary. Vary the last strip. */
#ifdef __aarch64__
        long n = 4 * (row % 6);
        int joined = table[k].ref == ref_dot2;
        int fold = table[k].state;
#else
        long n = row % (LANES - 1);
        int joined = 0, fold = 0;
#endif
        if (joined) {
            /* This NEON entry starts from zero and returns s and c together. */
            float out[9], v[4];
            for (int j = 0; j < 9; j++) out[j] = 123456.75f;
            table[k].run((long)got[0], (long)got[1], (long)out, n / 4, 0, 0, 0, 0, 0, 0, 0);
            for (int i = 0; i < 4; i++) {
                v[2] = v[3] = 0;
                for (long b = i; b < n; b += 4) {
                    v[0] = want[0][b];
                    v[1] = want[1][b];
                    ref_dot2(v, f);
                }
                wrong += differs(out[i], v[2]) + differs(out[4 + i], v[3]);
            }
            wrong += out[8] != 123456.75f;
            for (int j = 0; j < 2; j++)
                for (int i = 0; i < LANES; i++) wrong += bits(got[j][i]) != bits(want[j][i]);
            continue;
        }

        long at = 0;
        do {
            long done = call(table[k].run, table[k].arrays, at, n - at, f);
            if (done < 0 || done > n - at || (n && !done)) return wrong + 1;
            for (long i = at; i < at + done; i++) {
                /* A NEON reduction reuses four accumulators across blocks.
                 * RVV steps take a separate accumulator for each active lane. */
                long acc = fold ? i % 4 : i;
                float v[6];
                v[0] = want[0][acc];
                for (int j = 1; j < 6; j++) v[j] = want[j][i];
                table[k].ref(v, f);
                want[0][acc] = v[0];
                for (int j = 1; j < 6; j++) want[j][i] = v[j];
            }
            at += done;
            /* A later strip can overwrite an earlier out-of-range store. */
            for (int j = 0; j < 6; j++) {
                long end = fold && j == 0 && at > 4 ? 4 : at;
                for (int i = 0; i < LANES; i++)
                    wrong += i < end ? differs(got[j][i], want[j][i])
                                     : bits(got[j][i]) != bits(want[j][i]);
            }
        } while (at < n);
    }
    return wrong;
}

/* The two integer leaves have fixed 32-byte inputs. */
#ifdef __aarch64__
extern void as_if_arm64_sdot_block32(const int8_t *, const int8_t *, int32_t *);
extern void as_if_arm64_sdot_gemm_2x2_block32(const int8_t *, const int8_t *, const int8_t *, const int8_t *, int32_t *);
#else
extern int32_t as_if_rvv_quantdot_block32(const int8_t *, const int8_t *);
extern void as_if_rvv_gemm_2x2_block32(const int8_t *, const int8_t *, const int8_t *, const int8_t *, int32_t *);
#endif
static uint64_t integers(int matrix) {
    uint64_t wrong = 0;
    seed = 1;
    for (int row = 0; row < ROWS; row++) {
        int8_t in[4][32];
        int32_t out[16] = {0}, want[4] = {0};
        for (int j = 0; j < 4; j++)
            for (int i = 0; i < 32; i++) {
                int x = (int8_t)next();
                if (row < 4) x = row & (j < 2 ? 1 : 2) ? -128 : 127;
                in[j][i] = (int8_t)(j < 2 ? x >> 4 : x);
            }
        for (int j = 0; j < 4; j++)
            for (int i = 0; i < 32; i++) want[j] += in[j >> 1][i] * in[2 + (j & 1)][i];
        if (matrix) {
#ifdef __aarch64__
            as_if_arm64_sdot_gemm_2x2_block32(in[0], in[1], in[2], in[3], out);
            for (int j = 0; j < 4; j++) out[j] = out[4 * j] + out[4 * j + 1] + out[4 * j + 2] + out[4 * j + 3];
#else
            as_if_rvv_gemm_2x2_block32(in[0], in[1], in[2], in[3], out);
#endif
        } else {
#ifdef __aarch64__
            as_if_arm64_sdot_block32(in[0], in[2], out);
            out[0] += out[1] + out[2] + out[3];
#else
            out[0] = as_if_rvv_quantdot_block32(in[0], in[2]);
#endif
        }
        for (int j = 0; j < (matrix ? 4 : 1); j++) wrong += out[j] != want[j];
    }
    return wrong;
}

/* The norm guard returns one mask for d < 0 and one for |d| <= eps. */
#ifdef __aarch64__
extern void as_if_hypotf_lt_block4(const float *, const float *, uint32_t *, uint32_t *, float, float, float);
#else
extern size_t as_if_hypotf_lt_rvv(size_t, const float *, const float *, uint8_t *, uint8_t *, float, float, float);
#endif
static uint64_t norms(void) {
    uint64_t wrong = 0;
    seed = 2;
    for (int row = 0; row < NORM_ROWS; row++) {
        float x[NORM_LANES], y[NORM_LANES];
        for (int i = 0; i < NORM_LANES; i++) {
            x[i] = draw();
            y[i] = draw();
        }
        /* Put the cut on one lane's rounded square sum so both masks occur. */
        float r = value(bits(draw()) & 0x7fffffff), eps = value(bits(draw()) & 0x7fffffff);
        float cut = row & 1 ? FMA(y[0], y[0], x[0] * x[0]) : r * r;
        if (row & 2) eps = 0;
        /* The range tests are strict. Hit each bound with the other term small. */
        if (row & 4) {
            x[1] = y[2] = r;
            x[2] = y[1] = 0;
        }
#ifdef __aarch64__
        uint32_t lt[4] = {1, 1, 1, 1}, near[4] = {1, 1, 1, 1};
        size_t n = 4;
        as_if_hypotf_lt_block4(x, y, lt, near, r, -cut, eps);
#else
        uint8_t lt[(NORM_LANES + 7) / 8] = {0}, near[(NORM_LANES + 7) / 8] = {0};
        size_t request = (size_t)row % NORM_LANES;
        size_t n = as_if_hypotf_lt_rvv(request, x, y, lt, near, r, -cut, eps);
        if (n > request) { /* Bound the comparison even on a bad return. */
            wrong++;
            continue;
        }
        if (request && !n) wrong++;
        lengths[2 * row] = "0123456789abcdef"[n >> 4];
        lengths[2 * row + 1] = "0123456789abcdef"[n & 15];
#endif
        for (size_t i = 0; i < n; i++) {
            float d = FMA(y[i], y[i], FMA(x[i], x[i], -cut));
            int in = __builtin_fabsf(x[i]) < r && __builtin_fabsf(y[i]) < r;
#ifdef __aarch64__
            wrong += lt[i] != -(uint32_t)(in && d < 0) || near[i] != -(uint32_t)(in && __builtin_fabsf(d) <= eps);
#else
            wrong += (lt[i / 8] >> i % 8 & 1) != (in && d < 0);
            wrong += (near[i / 8] >> i % 8 & 1) != (in && __builtin_fabsf(d) <= eps);
#endif
        }
    }
    return wrong;
}

static int run(void) {
    int bad = 0;
    int n = sizeof table / sizeof *table;
    for (int k = 0; k < n + 3; k++) {
        uint64_t wrong = k < n ? check(k) : k < n + 2 ? integers(k - n) : norms();
        text(k < n ? table[k].name : k == n ? "quantdot" : k == n + 1 ? "packed_gemm" : "hypot_lt");
        text(" ");
        word((uint32_t)wrong, '\n');
        bad |= wrong != 0;
    }
#ifndef __aarch64__
    text("hypot_vl ");
    emit(lengths, sizeof lengths);
    text("\n");
#endif
    return bad;
}
