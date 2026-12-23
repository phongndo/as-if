// attention.h and weights.h of benchmarks/llama_batch against scalar models of their order.
//
//   test SEED TRIALS THREADS   random shapes
//   test exp                   the exponential of the softmax for every number that can reach it
//
// Attention: all queries at once and random parts of the queries, with masks, lists of cells, holes,
// several streams and any number of threads up to THREADS, must give the words of the model.
// Softmax: many more rows of scores, because the rounding of a small weight rarely reaches a result.
// Weights: products with 1 to 80 columns must give the words of the model of a single column.
// A canary behind every work buffer finds a buffer that is too small.
// llama_batch.py builds this file, also with planted defects.
#include "ggml-cpu-impl.h"
#include "ggml-cpu.h"
#include "ggml-impl.h"
#include "ggml-quants.h"
#include "ggml.h"
#include "quants.h"
#include "simd-mappings.h"
#include "traits.h"

#include <atomic>
#include <barrier>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <numeric>
#include <thread>
#include <vector>

// The operators run in threads of this test, so it brings its own pool.
struct pool {
    std::barrier<>   all;
    std::atomic<int> chunk{ 0 };
    explicit pool(int n) : all(n) {}
};
static void barrier_of(ggml_threadpool * p) { ((pool *) p)->all.arrive_and_wait(); }
static void chunk_set(ggml_threadpool * p, int v) { ((pool *) p)->chunk = v; }
static int  chunk_add(ggml_threadpool * p, int v) { return ((pool *) p)->chunk.fetch_add(v); }
#define ggml_barrier              barrier_of
#define ggml_threadpool_chunk_set chunk_set
#define ggml_threadpool_chunk_add chunk_add

namespace ggml::cpu::repack {
class tensor_traits_base : public ggml::cpu::tensor_traits { // as in repack.cpp
  public:
    virtual int repack(ggml_tensor * t, const void * data, size_t size) = 0;
};
} // namespace ggml::cpu::repack

#include "one-order/attention.h"
#include "one-order/weights_repack.h"

static uint64_t state = 88172645463325252ull;
static uint64_t bits() {
    state ^= state << 13, state ^= state >> 7, state ^= state << 17;
    return state * 0x2545f4914f6cdd1dull;
}
static int   draw(int a, int b) { return a + (int) ((bits() >> 20) % (b - a + 1)); }
static float real() { return ((int64_t) (bits() >> 40) - (1 << 23)) * 0x1p-23f; }
static float once(float x) { // no fused or wider arithmetic across this point
    volatile float y = x;
    return y;
}
static long different(const float * a, const float * b, size_t n) {
    long d = 0;
    for (size_t i = 0; i < n; i++) { d += memcmp(a + i, b + i, 4) != 0; }
    return d;
}

// Runs f(params) on n threads with a work buffer of `size` bytes and looks behind it
static void run(int n, size_t size, const std::function<void(ggml_compute_params *)> & f) {
    std::vector<uint8_t> work(size + 4096, 0xa5);
    pool p(n);
    std::vector<std::thread> threads;
    for (int i = 0; i < n; i++) {
        threads.emplace_back([&, i] {
            ggml_compute_params params = { i, n, size, work.data(), (ggml_threadpool *) &p, false };
            f(&params);
        });
    }
    for (auto & t : threads) { t.join(); }
    for (size_t i = size; i < work.size(); i++) {
        if (work[i] != 0xa5) {
            printf("write %zu bytes behind the work buffer\n", i - size);
            exit(1);
        }
    }
}

// ---------------------------------------------------------------- attention

struct attention_case {
    int dk, dv, heads, key_heads, streams, key_streams, queries, columns, cells;
    bool half, masked;
    float scale;
    std::vector<float>    q, k, v; // [stream][head][query or cell][size]
    std::vector<uint16_t> mask;    // [stream][query][column]
    std::vector<int32_t>  list;    // [stream][column], or empty
};

static float weight(float x) { // ggml_v_expf for one number
    const float shift = 0x1.8p23f, n = once(fmaf(x, 0x1.715476p+0f, shift)) - shift;
    const float b = fmaf(-n, 0x1.7f7d1cp-20f, fmaf(-n, 0x1.62e4p-1f, x));
    if (!(fabsf(n) <= 192)) { return 0; }
    const float u = once(b * b);
    const float high = fmaf(0x1.0e4020p-7f, b, 0x1.573e2ep-5f), mid = fmaf(0x1.555e66p-3f, b, 0x1.fffdb6p-2f), low = fmaf(0x1.ffffecp-1f, b, 1.0f);
    return (float) ldexp((double) fmaf(fmaf(high, u, mid), u, low), (int) n);
}

// The formulas at the top of attention.h, without any hidden cell. [stream][query][head][dv]
static std::vector<float> attention_model(const attention_case & c) {
    std::vector<float> out((size_t) c.streams * c.queries * c.heads * c.dv), score(c.columns);
    for (int s = 0; s < c.streams; s++) for (int h = 0; h < c.heads; h++) for (int i = 0; i < c.queries; i++) {
        const float * q = &c.q[((size_t) (s * c.heads + h) * c.queries + i) * c.dk];
        const size_t  base = (size_t) (s / (c.streams / c.key_streams) * c.key_heads + h / (c.heads / c.key_heads)) * c.cells;
        float top = -INFINITY;
        for (int j = 0; j < c.columns; j++) {
            const uint16_t m = c.masked ? c.mask[((size_t) s * c.queries + i) * c.columns + j] : 0;
            const int cell = c.list.empty() ? j : c.list[s * c.columns + j];
            score[j] = -INFINITY;
            if (m == 0xfc00 || cell < 0) { continue; }
            const float * k = &c.k[(base + cell) * c.dk];
            float lane[16] = {}, p[4];
            for (int d = 0; d < c.dk; d++) { lane[d % 16] = fmaf(q[d], k[d], lane[d % 16]); }
            for (int g = 0; g < 4; g++) { p[g] = once(once(lane[4 * g] + lane[4 * g + 2]) + once(lane[4 * g + 1] + lane[4 * g + 3])); }
            score[j] = once(fmaf(once(once(p[0] + p[1]) + once(p[2] + p[3])), c.scale, _cvtsh_ss(m)));
            top = std::max(top, score[j]);
        }
        if (top == -INFINITY) { continue; }
        float * o = &out[((size_t) (s * c.queries + i) * c.heads + h) * c.dv];
        int64_t units = 0;
        for (int j = 0; j < c.columns; j++) {
            if (score[j] == -INFINITY) { continue; }
            const float   w = weight(once(score[j] - top));
            const float * v = &c.v[(base + (c.list.empty() ? j : c.list[s * c.columns + j])) * c.dv];
            units += llrint((double) w * 0x1p40);
            for (int d = 0; d < c.dv; d++) { o[d] = fmaf(w, v[d], o[d]); }
        }
        const float inverse = 1.0f / (float) ((double) units * 0x1p-40);
        for (int d = 0; d < c.dv; d++) { o[d] = once(once(o[d] + 0.0f) * inverse); }
    }
    return out;
}

// The queries [from, to) through the operator
static std::vector<float> attention_words(const attention_case & c, int from, int to, int threads) {
    const int  n = to - from;
    const auto type = c.half ? GGML_TYPE_F16 : GGML_TYPE_F32;
    ggml_context * x = ggml_init({ (c.q.size() + c.k.size() + c.v.size()) * 4 + c.mask.size() * 2 + (size_t) c.streams * (n * c.heads * c.dv + c.columns) * 4 + (1 << 20), nullptr, false });
    ggml_tensor * q = ggml_new_tensor_4d(x, GGML_TYPE_F32, c.dk, n, c.heads, c.streams);
    ggml_tensor * k = ggml_new_tensor_4d(x, type, c.dk, c.cells, c.key_heads, c.key_streams);
    ggml_tensor * v = ggml_new_tensor_4d(x, type, c.dv, c.cells, c.key_heads, c.key_streams);
    ggml_tensor * mask = c.masked ? ggml_new_tensor_4d(x, GGML_TYPE_F16, c.columns, n, 1, c.streams) : nullptr;
    ggml_tensor * list = c.list.empty() ? nullptr : ggml_new_tensor_2d(x, GGML_TYPE_I32, c.columns, c.streams);
    for (int s = 0; s < c.streams; s++) {
        for (int h = 0; h < c.heads; h++) {
            memcpy((char *) q->data + s * q->nb[3] + h * q->nb[2], &c.q[((size_t) (s * c.heads + h) * c.queries + from) * c.dk], (size_t) n * c.dk * 4);
        }
        if (mask) { memcpy((char *) mask->data + s * mask->nb[3], &c.mask[((size_t) s * c.queries + from) * c.columns], (size_t) n * c.columns * 2); }
    }
    for (auto [t, from_words] : { std::pair{ k, &c.k }, std::pair{ v, &c.v } }) {
        if (c.half) { ggml_fp32_to_fp16_row(from_words->data(), (ggml_fp16_t *) t->data, from_words->size()); }
        else { memcpy(t->data, from_words->data(), from_words->size() * 4); }
    }
    if (list) { memcpy(list->data, c.list.data(), c.list.size() * 4); }
    ggml_tensor * o = list ? ggml_flash_attn_ext_rows(x, q, k, v, mask, list, c.scale, 0, 0) : ggml_flash_attn_ext(x, q, k, v, mask, c.scale, 0, 0);
    const one_order::attention_plan p = one_order::plan_attention(o, threads);
    if (!p.supported) {
        printf("unsupported attention\n");
        exit(1);
    }
    run(threads, 64 + p.shared + threads * p.per_thread, [&](ggml_compute_params * params) { one_order::forward_attention(params, o); });
    std::vector<float> out((float *) o->data, (float *) o->data + ggml_nelements(o));
    ggml_free(x);
    return out;
}

static attention_case attention_draw(int trial) {
    attention_case c;
    c.key_heads = draw(1, 3), c.heads = c.key_heads * draw(1, 3);
    c.dk = 16 * draw(1, 8), c.dv = 16 * draw(1, 9);
    c.streams = trial % 4 == 0 || trial % 4 == 3 ? draw(2, 3) : 1;
    c.key_streams = trial % 4 == 3 ? 1 : c.streams; // one cache for all streams
    c.half = trial % 3 != 0, c.masked = trial % 7 != 0 || trial % 4 >= 2; // a list needs a mask
    c.scale = 1 / sqrtf(c.dk);
    c.queries = trial % 5 == 0 ? draw(64, 150) : trial % 5 == 1 ? 1 : draw(2, 63);
    if (c.queries == 1 && c.streams == 1 && trial % 2) { c.key_heads = c.heads = 1; } // fewer rows than threads
    c.cells = trial % 6 == 0 ? draw(512, 700) : draw(c.queries, 400);
    c.columns = trial % 4 >= 2 ? draw(std::max(1, c.cells / 2), c.cells) : c.cells;
    c.q.resize((size_t) c.streams * c.heads * c.queries * c.dk);
    c.k.resize((size_t) c.key_streams * c.key_heads * c.cells * c.dk);
    c.v.resize((size_t) c.key_streams * c.key_heads * c.cells * c.dv);
    const bool tiny = trial % 9 == 0; // products that underflow, for the sign of zero
    for (auto & x : c.q) { x = real() * (tiny || trial % 7 == 0 ? 20.f : 2.f); }
    for (auto & x : c.k) { x = real() * 2; }
    for (auto & x : c.v) { x = tiny ? (bits() >> 62 ? 0.f : real() * 1e-30f) : real(); }
    if (c.half) {
        for (auto * a : { &c.k, &c.v }) { for (auto & x : *a) { x = _cvtsh_ss(_cvtss_sh(x, 0)); } }
    }
    c.mask.assign((size_t) c.streams * c.queries * c.columns, 0xfc00);
    const int kind = draw(0, 3);
    for (size_t j = 0; j < c.mask.size(); j++) {
        const int column = j % c.columns, query = j / c.columns % c.queries;
        const bool seen = kind == 0 ? column <= c.columns - c.queries + query // a causal mask
                        : kind == 1 ? bits() >> 62 != 0
                        : kind == 2 ? column / 64 % 2 == query % 2 // whole tiles are hidden
                        : true;
        if (seen) { c.mask[j] = kind == 1 && column % 5 == 0 ? _cvtss_sh(-0.5f * (column % 9), 0) : 0; }
    }
    if (trial % 4 >= 2) {
        std::vector<int> cells(c.cells);
        std::iota(cells.begin(), cells.end(), 0);
        for (int s = 0; s < c.streams; s++) {
            for (int i = c.cells - 1; i > 0; i--) { std::swap(cells[i], cells[draw(0, i)]); }
            for (int j = 0; j < c.columns; j++) { c.list.push_back(j > c.columns * 9 / 10 ? -1 : cells[j]); }
            for (int j = c.columns * 9 / 10 + 1; j < c.columns; j++) { // ggml hides padding in the mask too
                for (int i = 0; i < c.queries; i++) { c.mask[((size_t) s * c.queries + i) * c.columns + j] = 0xfc00; }
            }
        }
    }
    return c;
}

// Rows of scores through softmax() against the formulas for top, weight and total
static void softmax(int rows, long & words, long & bad) {
    std::vector<float> s(256), want(256);
    for (int i = 0; i < rows; i++) {
        const int n = i % 16 ? 16 * draw(1, 4) : 256;
        const float shift = real() * 30, range = draw(0, 3) ? 24.f : 120.f;
        float top = -INFINITY;
        for (int j = 0; j < n; j++) {
            s[j] = bits() >> 61 ? once(shift - fabsf(real()) * range) : -INFINITY;
            top = std::max(top, s[j]);
        }
        int64_t units = 0;
        for (int j = 0; j < n; j++) {
            want[j] = s[j] == -INFINITY ? 0 : weight(once(s[j] - top));
            units += llrint((double) want[j] * 0x1p40);
        }
        const float inverse = top == -INFINITY ? 0 : 1.0f / (float) ((double) units * 0x1p-40), got = one_order::softmax(n, s.data());
        const long d = different(&got, &inverse, 1) + different(s.data(), want.data(), n);
        if (d && !bad) { printf("softmax: %ld of %d words differ in row %d\n", d, n + 1, i); }
        words += n + 1;
        bad += d;
    }
}

// Every x from -0 down to -inf: the weight lies in [+0, 1], and is +0 for -inf. BatchOrder.lean assumes this.
static int exponential() {
    long outside = 0;
    for (uint64_t u = 0x80000000; u <= 0xff800000; u += 16) {
        const __m512i x = _mm512_add_epi32(_mm512_set1_epi32((int) (uint32_t) u), _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));
        const __mmask16 used = _mm512_cmple_epu32_mask(x, _mm512_set1_epi32((int) 0xff800000));
        const __m512i w = _mm512_castps_si512(one_order::exp16(_mm512_castsi512_ps(x)));
        outside += __builtin_popcount(_mm512_mask_cmpgt_epu32_mask(used, w, _mm512_set1_epi32(0x3f800000)));
    }
    float ends[16];
    _mm512_storeu_ps(ends, one_order::exp16(_mm512_setr_ps(-INFINITY, 0.f, -0.f, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)));
    const float expected[3] = { 0.f, 1.f, 1.f };
    const long d = different(ends, expected, 3);
    printf("exponential: %u numbers, %ld outside [+0, 1], %ld of 3 ends differ\n", 0xff800000u - 0x80000000u + 1, outside, d);
    return outside || d;
}

// ---------------------------------------------------------------- weights

static float half(const uint8_t * p) {
    uint16_t h;
    memcpy(&h, p, 2);
    return _cvtsh_ss(h);
}

// One matrix row in the file's layout times one quantized column, with the order of weights.h
static float weight_model(ggml_type type, int k, const uint8_t * w, const uint8_t * x) {
    if (type == GGML_TYPE_Q8_0) {
        float r;
        ggml_vec_dot_q8_0_q8_0(k, &r, 0, w, 0, x, 0, 1);
        return r;
    }
    float sum = 0, minus = 0;
    if (type == GGML_TYPE_Q4_0) {
        for (int b = 0; b < k / 32; b++, w += 18, x += 34) {
            int dot = 0;
            for (int i = 0; i < 32; i++) { dot += ((i < 16 ? w[2 + i] & 15 : w[2 + i - 16] >> 4) - 8) * (int8_t) x[2 + i]; }
            sum = fmaf((float) dot, once(half(w) * half(x)), sum);
        }
        return sum;
    }
    for (int b = 0; b < k / 256; b++, x += 292) {
        int   total = 0, least = 0;
        float d;
        memcpy(&d, x, 4);
        if (type == GGML_TYPE_Q4_K) {
            for (int j = 0; j < 8; j++) { // 32 codes each, 6-bit scale and minimum
                const uint8_t * s = w + 4;
                const int scale = j < 4 ? s[j] & 63 : (s[j + 4] & 15) | (s[j - 4] >> 6) << 4;
                const int low = j < 4 ? s[j + 4] & 63 : s[j + 4] >> 4 | (s[j] >> 6) << 4;
                for (int i = 0; i < 32; i++) {
                    const int code = w[16 + j / 2 * 32 + i] >> (j % 2 * 4) & 15, y = (int8_t) x[4 + 32 * j + i];
                    total += scale * code * y;
                    least += low * y;
                }
            }
            sum = fmaf((float) total, once(half(w) * d), sum);
            minus = fmaf((float) least, once(half(w + 2) * d), minus);
            w += 144;
        } else {
            for (int i = 0; i < 256; i++) {
                const int part = i % 128 / 32, low = w[i / 128 * 64 + part % 2 * 32 + i % 32] >> (part / 2 * 4) & 15;
                const int code = (low | (w[128 + i / 128 * 32 + i % 32] >> (2 * part) & 3) << 4) - 32;
                total += code * (int8_t) x[4 + i] * (int8_t) w[192 + i / 16];
            }
            sum = fmaf((float) total, once(half(w + 208) * d), sum);
            w += 210;
        }
    }
    return type == GGML_TYPE_Q4_K ? sum - minus : sum;
}

static void weights(int trial, int most_threads, long & words, long & bad) {
    static const ggml_type types[4] = { GGML_TYPE_Q4_0, GGML_TYPE_Q8_0, GGML_TYPE_Q4_K, GGML_TYPE_Q6_K };
    const ggml_type type = types[trial % 4], column = trial % 4 < 2 ? GGML_TYPE_Q8_0 : GGML_TYPE_Q8_K;
    const int k = (trial % 4 < 2 ? 32 * draw(1, 40) : 256 * draw(1, 4)), rows = 16 * draw(1, 9);
    const int batches = trial % 5 == 0 ? 2 : 1, n = trial % 3 == 0 ? 1 : draw(2, 80 / batches), kind = trial / 4 % 5;
    const size_t row = ggml_row_size(type, k), size = row * rows;
    std::vector<float> f((size_t) rows * k), x((size_t) batches * n * k), want((size_t) batches * n * rows);
    for (auto & y : f) { y = real() * (bits() >> 61 ? 1.f : 4.f); }
    for (size_t i = 0; i < x.size(); i++) {
        x[i] = kind == 1 ? draw(-3, 3) * 0.25f      // equal magnitudes with both signs
             : kind == 2 && i / 64 % 3 == 0 ? 0.f   // zero blocks
             : real();
        if (kind == 3 && bits() % 997 == 0) { x[i] = bits() >> 63 ? INFINITY : NAN; }
    }
    std::vector<uint8_t> w(size);
    ggml_quantize_chunk(type, f.data(), w.data(), 0, rows, k, nullptr);
    std::vector<uint8_t> y(ggml_row_size(column, k));
    for (int c = 0; c < batches * n; c++) {
        ggml_get_type_traits_cpu(column)->from_float(&x[(size_t) c * k], y.data(), k);
        for (int r = 0; r < rows; r++) { want[(size_t) c * rows + r] = weight_model(type, k, &w[r * row], y.data()); }
    }
    ggml_context * ctx = ggml_init({ size + (x.size() + want.size()) * 4 + (1 << 20), nullptr, false });
    ggml_tensor * a = ggml_new_tensor_2d(ctx, type, k, rows), * b = ggml_new_tensor_3d(ctx, GGML_TYPE_F32, k, n, batches);
    ggml_tensor * a3 = ggml_new_tensor_3d(ctx, type, k, 16, 2);
    ggml_tensor * o = ggml_mul_mat(ctx, a, b);
    using traits = ggml::cpu::repack::one_order_traits;
    auto * t = (traits *) traits::find(a);
    if (!t || traits::find(a3)) {
        printf("wrong choice of kernels\n");
        exit(1);
    }
    memcpy(b->data, x.data(), x.size() * 4);
    t->repack(a, w.data(), size);
    const int threads = 1 + trial % most_threads;
    size_t need = 0;
    t->work_size(threads, o, need);
    run(threads, need, [&](ggml_compute_params * params) { t->compute_forward(params, o); });
    const long d = different((const float *) o->data, want.data(), want.size());
    if (d && !bad) { printf("%s: %ld of %zu words differ, k %d rows %d columns %d x %d threads %d kind %d\n", ggml_type_name(type), d, want.size(), k, rows, n, batches, threads, kind); }
    words += want.size();
    bad += d;
    ggml_free(ctx);
}

int main(int argc, char ** argv) {
    if (argc == 2 && !strcmp(argv[1], "exp")) { return exponential(); }
    if (argc != 4) { return 2; }
    state += strtoull(argv[1], nullptr, 10) * 7919;
    const int trials = atoi(argv[2]), threads = atoi(argv[3]);
    ggml_cpu_init();
    long words = 0, bad = 0, parts = 0;
    for (int i = 0; i < trials; i++) {
        const attention_case     c = attention_draw(i);
        const std::vector<float> want = attention_model(c);
        const size_t             row = (size_t) c.heads * c.dv;
        const auto check = [&](int from, int to, int n) {
            const std::vector<float> got = attention_words(c, from, to, n);
            long d = 0;
            for (int s = 0; s < c.streams; s++) { d += different(&got[s * (to - from) * row], &want[((size_t) s * c.queries + from) * row], (to - from) * row); }
            if (d && !bad) { printf("attention: %ld of %zu words differ in trial %d, queries %d to %d of %d, threads %d\n", d, got.size(), i, from, to, c.queries, n); }
            words += got.size();
            bad += d;
        };
        check(0, c.queries, 1 + i % threads);
        for (int from = 0; c.queries > 1 && from < c.queries; parts++) {
            const int to = draw(0, 2) ? draw(from + 1, c.queries) : from + 1;
            check(from, to, 1 + parts % threads);
            from = to;
        }
    }
    printf("attention: %d shapes, %ld parts, %ld words, %ld differ\n", trials, parts, words, bad);
    long words1 = 0, bad1 = 0;
    softmax(2000 * trials, words1, bad1);
    printf("softmax: %d rows, %ld words, %ld differ\n", 2000 * trials, words1, bad1);
    long words2 = 0, bad2 = 0;
    for (int i = 0; i < 4 * trials; i++) { weights(i, threads, words2, bad2); }
    printf("weights: %d products, %ld words, %ld differ\n", 4 * trials, words2, bad2);
    return bad || bad1 || bad2;
}
