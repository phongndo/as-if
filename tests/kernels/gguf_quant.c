// The lane searches of benchmarks/gguf_quant/lanes.patch against the scalar code of llama.cpp, by bits. See gguf_quant.py.
//   rows SEED ROUNDS     quantize_q2_K to quantize_q6_K of the patched file against the stock file, linked as stock_quantize_*
//   search SEED TRIALS   each lane search against the scalar search of the same file, with free weights
//   round                rounding after the clamp against nearest_int, for every binary32 in its range
#include SOURCE

#include <stdio.h>
#include <stdlib.h>

// What ggml-quants.c needs from the rest of ggml
size_t ggml_row_size(enum ggml_type type, int64_t n) {
    switch (type) {
        case GGML_TYPE_Q2_K: return n/QK_K*sizeof(block_q2_K);
        case GGML_TYPE_Q3_K: return n/QK_K*sizeof(block_q3_K);
        case GGML_TYPE_Q4_K: return n/QK_K*sizeof(block_q4_K);
        case GGML_TYPE_Q5_K: return n/QK_K*sizeof(block_q5_K);
        case GGML_TYPE_Q6_K: return n/QK_K*sizeof(block_q6_K);
        default: abort();
    }
}
size_t ggml_type_size(enum ggml_type type) { return ggml_row_size(type, QK_K); }
const char * ggml_type_name(enum ggml_type type) { (void) type; return "?"; }
void ggml_abort(const char * file, int line, const char * fmt, ...) { fprintf(stderr, "%s:%d: %s\n", file, line, fmt); abort(); }
void ggml_critical_section_start(void) {}
void ggml_critical_section_end(void) {}

typedef size_t quantize(const float *, void *, int64_t, int64_t, const float *);
quantize stock_quantize_q2_K, stock_quantize_q3_K, stock_quantize_q4_K, stock_quantize_q5_K, stock_quantize_q6_K;

static uint64_t state;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state*0x2545F4914F6CDD1Dull; }
static float uniform(void) { return (rnd() >> 40)*0x1p-24f; }
static float gauss(void) { float s = 0; for (int i = 0; i < 12; ++i) s += uniform(); return s - 6; }
static float word(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static const char * const CLASS[] = { "normal", "small integers", "sparse", "constant", "one sign", "outliers", "nearly constant",
    "many exponents", "any finite word", "subnormal", "BF16", "infinities and NaN", "zeros of both signs", "grid",
    "NaN beside zero weights", "NaN with a payload" };
enum { CLASSES = sizeof(CLASS)/sizeof(*CLASS), ALONE = CLASSES - 2 };
static void fill(int c, float * x, int n) {
    const float scale = ldexpf(1, (int) (rnd() % 40) - 25), sign = rnd() & 1 ? 1 : -1;
    int left = 0;
    float a = 0, b = 0;
    for (int i = 0; i < n; ++i) {
        if (left-- == 0) { left = 15 + rnd() % 60; a = gauss()*scale; b = uniform(); }
        const float g = gauss();
        switch (c) {
            case 0: case ALONE: case ALONE + 1: x[i] = g*scale; break;
            case 1: x[i] = (float) ((int) (rnd() % 9) - 4)*scale; break;
            case 2: x[i] = rnd() % 8 ? 0 : g*scale; break;
            case 3: x[i] = a; break;
            case 4: x[i] = sign*fabsf(g)*scale; break;
            case 5: x[i] = rnd() % 60 ? g*scale : g*scale*1000; break;
            case 6: x[i] = a*(1 + (float) ((int) (rnd() % 5) - 2)*0x1p-22f); break;
            case 7: x[i] = ldexpf(g, (int) (rnd() % 60) - 30); break;
            case 8: do x[i] = word((uint32_t) rnd()); while (!isfinite(x[i])); break;
            case 9: x[i] = ldexpf(g, -120 - (int) (rnd() % 30)); break;
            case 10: { const float v = g*scale; uint32_t u; memcpy(&u, &v, 4); x[i] = word(u & 0xffff0000u); } break;
            case 11: { const int r = rnd() % 200; x[i] = r == 0 ? INFINITY : r == 1 || b < 0.02f ? -INFINITY : r == 2 ? NAN : r == 3 ? -NAN : g*scale; } break;
            case 12: x[i] = left % 3 == 0 ? (rnd() & 256 ? 0.f : -0.f) : b < 0.3f ? 0.f : g*scale; break;
            case 13: x[i] = roundf(g*3)*a; break;
        }
    }
}

// In most groups of 16 the only weight that is not zero belongs to a NaN. Then make_qx_quants returns the scale 0 and
// make_qx_quants_lanes returns NaN. The blocks must be equal all the same.
// With PAYLOAD there are more NaNs, half of them with other bits than NAN. nearest_int turns those bits into a level, and which of two
// NaNs survives an addition is the compiler's choice, so stock from GCC and from Clang differ there too. That lies outside the claim.
static void alone(bool payload, float * x, float * w, int per_row, int nrow) {
    for (int g = 0; g < 16*per_row; ++g) {
        if (rnd() % 4 == 0) continue;
        const int at = rnd() % 16;
        const float only = ldexpf(uniform() + 0.5f, rnd() % 2 ? 0 : (int) (rnd() % 200) - 100);
        for (int i = 0; i < 16; ++i) w[16*g + i] = i == at ? only : 0;
        for (int r = 0; r < nrow; ++r) for (int i = 0; i < 16; ++i) {
            const uint32_t sign = (uint32_t) rnd() << 31, bits = payload && rnd() % 2 ? 1 + rnd() % 0x7fffff : 0x400000;
            if (i == at ? rnd() % 8 != 0 : payload && rnd() % 16 == 0) x[256*per_row*r + 16*g + i] = word(0x7f800000u | sign | bits);
        }
    }
}

static long rows(long rounds) {
    static const struct { const char * name; quantize * stock, * lanes; enum ggml_type type; } T[] = {
        { "Q2_K", stock_quantize_q2_K, quantize_q2_K, GGML_TYPE_Q2_K }, { "Q3_K", stock_quantize_q3_K, quantize_q3_K, GGML_TYPE_Q3_K },
        { "Q4_K", stock_quantize_q4_K, quantize_q4_K, GGML_TYPE_Q4_K }, { "Q5_K", stock_quantize_q5_K, quantize_q5_K, GGML_TYPE_Q5_K },
        { "Q6_K", stock_quantize_q6_K, quantize_q6_K, GGML_TYPE_Q6_K } };
    static float x[256*64], w[256*64];
    static uint8_t a[256*64], b[256*64];
    long bad = 0, total = 0, outside = 0, unclaimed = 0;
    for (long r = 0; r < rounds; ++r) for (int c = 0; c < CLASSES; ++c) {
        const int per_row = 1 + rnd() % 9, nrow = 1 + rnd() % 5, n = per_row*nrow, kind = rnd() % 6;
        fill(c, x, 256*n);
        for (int i = 0; i < 256*per_row; ++i) { // importance: positive, a third, none, huge, tiny, equal
            const float g = gauss();
            w[i] = kind == 0 ? g*g : kind == 1 ? (rnd() % 3 ? 0 : g*g) : kind == 2 ? 0 : kind == 3 ? g*g*1e30f : kind == 4 ? g*g*1e-30f : 1;
        }
        if (c >= ALONE) alone(c > ALONE, x, w, per_row, nrow);
        for (int t = 0; t < 5; ++t) for (int weighted = 0; weighted < 2; ++weighted) {
            const size_t size = ggml_row_size(T[t].type, QK_K);
            memset(a, 0xAA, sizeof(a));
            memset(b, 0xAA, sizeof(b));
            T[t].stock(x, a, nrow, 256*per_row, weighted ? w : NULL);
            T[t].lanes(x, b, nrow, 256*per_row, weighted ? w : NULL);
            if (c > ALONE) {
                for (int i = 0; i < n; ++i) outside += memcmp(a + i*size, b + i*size, size) != 0;
                unclaimed += n;
                continue;
            }
            total += n;
            if (!memcmp(a, b, sizeof(a))) continue;
            for (int i = 0; i <= n; ++i) if (memcmp(a + i*size, b + i*size, size) && bad++ < 5) {
                printf("%s, %s weights, %s: block %d of %d differs\n", T[t].name, weighted ? "with" : "no", CLASS[c], i, n);
            }
        }
    }
    printf("rows: %ld blocks of 256, %ld differ\n", total, bad);
    printf("not claimed, NaN with a payload: %ld blocks, %ld differ\n", unclaimed, outside);
    return bad;
}

enum { FAR = 7 };
static float element(int c, float a) {
    const float g = (uniform() + uniform() + uniform() - 1.5f)*a;
    switch (c) {
        case 0: return g;
        case 1: return -fabsf(g);
        case 2: return fabsf(g);
        case 3: return -a*(1 + (float) (rnd() % 7)*0x1p-23f);
        case 4: return (float) ((int) (rnd() % 5) - 4)*a;
        case 5: return rnd() % 12 ? -a : g*100;
        case 6: return rnd() % 3 ? 0 : g;
        // A cluster a few units wide and far values, which search() gives next to no weight. When a candidate splits the cluster into two
        // levels, the fitted minimum lies at the cluster. Then the next scale is so large that nearest_int wraps for the far values
        case FAR: return rnd() % 16 ? -a*(1 + (float) (rnd() % 16)*0x1p-23f) : -a*(2 + 100*uniform());
        default: return ldexpf(g, (int) (rnd() % 40) - 30);
    }
}
static float weight(int c) {
    const float u = uniform() + 1e-3f;
    return c == 0 ? u : c == 1 ? (rnd() % 4 ? 0 : u) : c == 2 ? ldexpf(u, (int) (rnd() % 60) - 40) : c == 3 ? (rnd() % 10 ? 1e-7f*u : u) : 1;
}

static long search(long trials) {
    // the calls in ggml-quants.c: function (2, 3 or x), block, largest level, first numerator, step, steps, absolute error
    static const struct { char f; int n, nmax; float rmin, rdelta; int nstep; bool mad; } CALL[] = {
        { '2', 16, 3, -0.5f, 0.1f, 15, true }, { '2', 32, 15, -1.f, 0.1f, 20, false }, { '2', 32, 31, -0.5f, 0.1f, 15, false },
        { '3', 16, 3, -0.9f, 0.05f, 36, false }, { '3', 32, 15, -0.9f, 0.05f, 36, false }, { '3', 32, 31, -0.9f, 0.05f, 36, false },
        { 'x', 16, 4, 0, 0, 0, false }, { 'x', 16, 32, 0, 0, 0, false } };
    enum { CALLS = sizeof(CALL)/sizeof(*CALL) };
    long bad = 0, total = 0, known = 0;
    for (long t = 0; t < trials; ++t) for (int c = 0; c < CALLS; ++c) {
        const int n = CALL[c].n, nmax = CALL[c].nmax;
        float x[32*QK_LANES], w[32*QK_LANES], scale[QK_LANES], min[QK_LANES] = { 0 };
        uint8_t L[32*QK_LANES], Laux[32], want[32];
        const bool squares = CALL[c].f == 'x' && rnd() & 1; // no weights
        bool only[QK_LANES]; // a NaN has the only weight
        for (int k = 0; k < QK_LANES; ++k) {
            const int kind = rnd() % 9, kind_w = rnd() % 5, inf = rnd() % 50;
            const float a = ldexpf(uniform() + 0.5f, (int) (rnd() % 30) - 20);
            for (int i = 0; i < n; ++i) {
                x[k*n + i] = inf == 0 || (inf == 1 && i == n/2) ? -INFINITY : inf == 2 && i == n/2 ? INFINITY : element(kind, a);
                w[k*n + i] = weight(kind_w);
                if (kind == FAR && x[k*n + i] < -1.5f*a) w[k*n + i] *= rnd() & 1 ? 0 : 1e-12f;
            }
            only[k] = CALL[c].f == 'x' && !squares && rnd() % 64 == 0;
            if (only[k]) {
                const int at = rnd() % n;
                for (int i = 0; i < n; ++i) w[k*n + i] = i == at ? w[k*n + i] + 1e-3f : 0;
                x[k*n + at] = rnd() & 1 ? NAN : -NAN;
            }
        }
        if (CALL[c].f == 'x') make_qx_quants_lanes(n, nmax, x, squares ? NULL : w, (int8_t *) L, scale);
        else make_qkx_quants_lanes(n, nmax, x, w, L, scale, min, CALL[c].rmin, CALL[c].rdelta, CALL[c].nstep, CALL[c].mad, CALL[c].f == '3');
        for (int k = 0; k < QK_LANES; ++k) {
            float s, m = 0;
            if (CALL[c].f == 'x') s = make_qx_quants(n, nmax, x + k*n, (int8_t *) want, 1, squares ? NULL : w + k*n);
            else if (CALL[c].f == '2') s = make_qkx2_quants(n, nmax, x + k*n, w + k*n, want, &m, Laux, CALL[c].rmin, CALL[c].rdelta, CALL[c].nstep, CALL[c].mad);
            else s = make_qkx3_quants(n, nmax, x + k*n, w + k*n, want, &m, Laux, CALL[c].rmin, CALL[c].rdelta, CALL[c].nstep, CALL[c].mad);
            ++total;
            if (only[k] && s == 0 && isnan(scale[k]) && !memcmp(want, L + k*n, n)) { ++known; continue; }
            if ((memcmp(&s, scale + k, 4) || memcmp(&m, min + k, 4) || memcmp(want, L + k*n, n)) && bad++ < 5) {
                printf("make_qk%c %d %d, lane %d: scale %a %a, min %a %a\n", CALL[c].f, n, nmax, k, s, scale[k], m, min[k]);
            }
        }
    }
    printf("search: %ld sub-blocks, %ld differ, %ld where only a NaN has a weight return NaN for 0\n", total, bad, known);
    return bad;
}

static long rounding(void) {
    static const int RANGE[][2] = { { 0, 3 }, { 0, 15 }, { 0, 31 }, { -4, 3 }, { -32, 31 } };
    long bad = 0, total = 0;
    for (uint32_t u = 0; u < 0x7f800000u; ++u) {
        if (word(u) > 4194303.f) break;
        for (int sign = 0; sign < 2; ++sign) {
            const float x = word(u | (uint32_t) sign << 31);
            for (int r = 0; r < 5; ++r) {
                const int lo = RANGE[r][0], hi = RANGE[r][1];
                float v = x;
                v = v > lo ? v : lo;
                v = v < hi ? v : hi;
                bad += (v + 12582912.f) - 12582912.f != (float) MAX(lo, MIN(hi, nearest_int(x)));
            }
            ++total;
        }
    }
    printf("round: %ld numbers, %ld differ\n", total, bad);
    return bad;
}

int main(int argc, char ** argv) {
    const char * mode = argc > 1 ? argv[1] : "";
    if (argc > 3) state = strtoull(argv[2], NULL, 10)*0x9E3779B97F4A7C15ull | 1;
    if (!strcmp(mode, "round")) return rounding() != 0;
    if (argc > 3 && !strcmp(mode, "rows")) return rows(atol(argv[3])) != 0;
    if (argc > 3 && !strcmp(mode, "search")) return search(atol(argv[3])) != 0;
    return 2;
}
