// The scale searches of benchmarks/gguf_quant/iq/lanes.patch against stock llama.cpp, by bits. See gguf_quant_iq.py.
//   rows SEED ROUNDS   quantize_iq* of the patched file against the stock file, linked as stock_quantize_iq*
#include SOURCE

#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef IQ_LANES
#error "SOURCE is not a patched file, so this would compare stock with stock"
#endif

// What ggml-quants.c needs from the rest of ggml
size_t ggml_row_size(enum ggml_type type, int64_t n) {
    switch (type) {
        case GGML_TYPE_IQ2_XXS: return n/QK_K*sizeof(block_iq2_xxs);
        case GGML_TYPE_IQ2_XS:  return n/QK_K*sizeof(block_iq2_xs);
        case GGML_TYPE_IQ2_S:   return n/QK_K*sizeof(block_iq2_s);
        case GGML_TYPE_IQ3_XXS: return n/QK_K*sizeof(block_iq3_xxs);
        case GGML_TYPE_IQ3_S:   return n/QK_K*sizeof(block_iq3_s);
        default: abort();
    }
}
size_t ggml_type_size(enum ggml_type type) { return ggml_row_size(type, QK_K); }
const char * ggml_type_name(enum ggml_type type) { (void) type; return "?"; }
void ggml_critical_section_start(void) {}
void ggml_critical_section_end(void) {}

// Both files stop at a block for which no neighbour has a finite distance. That must happen for the same calls.
static jmp_buf stopped;
static bool guarded;
void ggml_abort(const char * file, int line, const char * fmt, ...) {
    if (guarded) longjmp(stopped, 1);
    fprintf(stderr, "%s:%d: %s\n", file, line, fmt);
    abort();
}

typedef size_t quantize(const float *, void *, int64_t, int64_t, const float *);
quantize stock_quantize_iq2_xxs, stock_quantize_iq2_xs, stock_quantize_iq2_s, stock_quantize_iq3_xxs, stock_quantize_iq3_s;
void stock_iq2xs_init_impl(enum ggml_type type);
void stock_iq3xs_init_impl(int grid_size);

static uint64_t state;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state*0x2545F4914F6CDD1Dull; }
static float uniform(void) { return (rnd() >> 40)*0x1p-24f; }
static float gauss(void) { float s = 0; for (int i = 0; i < 12; ++i) s += uniform(); return s - 6; }
static float word(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static const char * const CLASS[] = { "normal", "zeros of both signs", "constant", "subnormal", "many exponents", "small integers", "tiny",
    "one large", "BF16", "large", "overflow", "infinities", "NaN", "exact ties", "huge element without weight", "negative weights" };
enum { CLASSES = sizeof(CLASS)/sizeof(*CLASS), TIES = CLASSES - 3, HUGE_ONE, NEGATIVE };

static void fill(int c, float * x, int n) {
    for (int b = 0; b < n; b += 32) {
        const float scale = ldexpf(1, (int) (rnd() % 30) - 20), a = gauss()*scale;
        const int kind = rnd() % 16, at = rnd() % 32, top = rnd() & 1 ? 15 : 5;
        for (int i = 0; i < 32; ++i) {
            const float g = gauss(), sign = rnd() & 1 ? 1 : -1;
            float * y = x + b + i;
            switch (c) {
                case 0: *y = g*scale; break;
                case 1: *y = kind > 3 && rnd() % 4 ? g*scale : 0*sign; break;
                case 2: *y = kind % 3 || rnd() % 8 ? a : -a; break;
                case 3: *y = word((uint32_t) rnd() & 0x807fffffu); break;
                case 4: *y = ldexpf(g, (int) (rnd() % 40) - 30); break;
                case 5: *y = (float) ((int) (rnd() % 17) - 8); break;
                case 6: *y = ldexpf(g, -50 + kind); break;
                case 7: *y = i == at ? 100*g : 1e-3f*g; break;
                case 8: { const float v = g*scale; uint32_t u; memcpy(&u, &v, 4); *y = word(u & 0xffff0000u); } break;
                case 9: *y = g*1e9f; break;
                case 10: *y = g*(kind < 8 ? 1e12f : 1e15f); break;
                case 11: *y = kind == 0 && i == at ? sign*INFINITY : g; break;
                case 12: *y = kind == 0 && i == at ? sign*word(0x7fc00000u | (rnd() & 1 ? 0 : (uint32_t) rnd() & 0x3fffffu)) : g; break;
                // The largest magnitude is 5 for IQ2 or 15 for IQ3. With the middle scale every even level is a tie
                case TIES: { int j = 1 + rnd() % top; j = i % 16 == 0 ? top : rnd() % 8 ? j | 1 : j; *y = ldexpf(sign*j, kind - 8); } break;
                // The search may flip the sign of the element that matters least. It is huge here, and nearest_int wraps
                case HUGE_ONE: *y = i % 8 == 3 ? ldexpf(g, 21 + rnd() % 14) : g; break;
                case NEGATIVE: *y = 1 + kind*0.0625f; break;
            }
        }
    }
}

static void importance(int c, float * w, int n) {
    const int kind = rnd() % 7;
    for (int i = 0; i < n; ++i) { // positive, a third, one in five, huge, tiny, equal, many exponents
        const float g = gauss(), u = uniform() + 1e-3f;
        w[i] = kind == 0 ? u : kind == 1 ? (rnd() % 3 ? 0 : g*g) : kind == 2 ? (i % 5 ? 0 : u) : kind == 3 ? g*g*1e30f
             : kind == 4 ? g*g*1e-30f : kind == 5 ? 1 : ldexpf(u, (int) (rnd() % 30) - 15);
        if (c == HUGE_ONE) w[i] = i % 8 == 3 ? 0 : u;
        if (c == TIES)     w[i] = 1;
        if (c == NEGATIVE) w[i] = -1;
    }
}

// false: the call has stopped
static bool call(quantize * f, const float * x, uint8_t * to, int nrow, int n_per_row, const float * w) {
    guarded = true;
    const bool ends = !setjmp(stopped);
    if (ends) f(x, to, nrow, n_per_row, w);
    guarded = false;
    return ends;
}

static long rows(long rounds) {
    static const struct { const char * name; quantize * stock, * lanes; enum ggml_type type; bool needs_weights; } T[] = {
        { "IQ2_XXS", stock_quantize_iq2_xxs, quantize_iq2_xxs, GGML_TYPE_IQ2_XXS, true },
        { "IQ2_XS",  stock_quantize_iq2_xs,  quantize_iq2_xs,  GGML_TYPE_IQ2_XS,  true },
        { "IQ2_S",   stock_quantize_iq2_s,   quantize_iq2_s,   GGML_TYPE_IQ2_S,   false },
        { "IQ3_XXS", stock_quantize_iq3_xxs, quantize_iq3_xxs, GGML_TYPE_IQ3_XXS, false },
        { "IQ3_S",   stock_quantize_iq3_s,   quantize_iq3_s,   GGML_TYPE_IQ3_S,   false } };
    enum { TYPES = sizeof(T)/sizeof(*T) };
    static float x[256*64], w[256*64];
    static uint8_t a[256*64], b[256*64];
    long bad = 0;
    for (int t = 0; t < TYPES; ++t) {
        if (T[t].type == GGML_TYPE_IQ3_XXS || T[t].type == GGML_TYPE_IQ3_S) {
            iq3xs_init_impl(T[t].type == GGML_TYPE_IQ3_XXS ? 256 : 512);
            stock_iq3xs_init_impl(T[t].type == GGML_TYPE_IQ3_XXS ? 256 : 512);
        } else {
            iq2xs_init_impl(T[t].type);
            stock_iq2xs_init_impl(T[t].type);
        }
    }
    for (int t = 0; t < TYPES; ++t) {
        const size_t size = ggml_row_size(T[t].type, QK_K);
        long total = 0, differ = 0, stops = 0, of_class[CLASSES] = { 0 };
        for (long r = 0; r < rounds; ++r) for (int c = 0; c < CLASSES; ++c) for (int weighted = T[t].needs_weights; weighted < 2; ++weighted) {
            const int per_row = 1 + rnd() % 4, nrow = 1 + rnd() % 3, n = per_row*nrow;
            fill(c, x, 256*n);
            importance(c, w, 256*per_row);
            memset(a, 0xAA, sizeof(a));
            memset(b, 0xAA, sizeof(b));
            const bool ends = call(T[t].stock, x, a, nrow, 256*per_row, weighted ? w : NULL);
            const bool same = call(T[t].lanes, x, b, nrow, 256*per_row, weighted ? w : NULL) == ends;
            if (same && !ends) { ++stops; continue; }
            total += n;
            of_class[c] += n;
            if (same && !memcmp(a, b, sizeof(a))) continue;
            if (differ++ < 5) printf("%s, %s weights, %s: %s\n", T[t].name, weighted ? "with" : "no", CLASS[c], same ? "a block differs" : "only one of the two stops");
        }
        for (int c = 0; c < CLASSES; ++c) if (!of_class[c]) { printf("%s, %s: no block, so nothing is shown\n", T[t].name, CLASS[c]); ++differ; }
        printf("%s: %ld blocks of 256, %ld calls differ, %ld calls stop in both\n", T[t].name, total, differ, stops);
        bad += differ;
    }
    return bad;
}

int main(int argc, char ** argv) {
    if (argc != 4 || strcmp(argv[1], "rows")) return 2;
    state = strtoull(argv[2], NULL, 10)*0x9E3779B97F4A7C15ull | 1;
    return rows(atol(argv[3])) != 0;
}
