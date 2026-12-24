// Three cases that benchmarks/llama_batch/one_order.patch leaves unequal, through the public interface of llama.cpp.
// From a program of an independent audit. llama_batch_gaps.py builds it, runs it with the switch on and off and reads its lines.
//   gaps products             ggml_mul_mat in plain memory: 1 column in a call against 7 and 16
//   gaps quant IN OUT         a copy of the file with its matrices in IQ4_NL
//   gaps grid MODEL N SHAPE.. all logits of one sequence as words, against the first shape. SHAPE is TOKENS:FLAG with the
//                             flag f for no flash attention, w for the full cache of a sliding window, or - for neither
#include "ggml-cpu.h"
#include "ggml.h"
#include "llama.h"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

[[noreturn]] static void stop(const std::string & s) { fprintf(stderr, "gaps: %s\n", s.c_str()); exit(2); }

static uint64_t state = 88172645463325252ull;
static float real() {
    state ^= state << 13, state ^= state >> 7, state ^= state << 17;
    return ((int64_t) ((state * 0x2545f4914f6cdd1dull) >> 40) - (1 << 23)) * 0x1p-23f;
}

enum { K = 512, ROWS = 64, COLUMNS = 16 };

// The product of a (K x ROWS x heads) with columns [from, to) of x. `permuted`: x is a view as in attention.
static std::vector<float> product(ggml_type t, const std::vector<uint8_t> & w, const std::vector<float> & x, int heads, int from, int to, int threads) {
    const bool permuted = heads > 1;
    const int n = to - from;
    ggml_context * c = ggml_init({ w.size() + (size_t) n * heads * (K + ROWS) * 8 + (4 << 20), nullptr, false });
    ggml_tensor * a = ggml_new_tensor_3d(c, t, K, ROWS, heads);
    memcpy(a->data, w.data(), w.size());
    ggml_tensor * b = permuted ? ggml_new_tensor_3d(c, GGML_TYPE_F32, K, heads, n) : ggml_new_tensor_3d(c, GGML_TYPE_F32, K, n, 1);
    memcpy(b->data, &x[(size_t) K * heads * from], (size_t) K * heads * n * 4);
    ggml_tensor * o = ggml_mul_mat(c, a, permuted ? ggml_permute(c, b, 0, 2, 1, 3) : b);
    ggml_cgraph * g = ggml_new_graph(c);
    ggml_build_forward_expand(g, o);
    ggml_cplan p = ggml_graph_plan(g, threads, nullptr);
    std::vector<uint8_t> work(p.work_size + 64);
    p.work_data = (uint8_t *) (((uintptr_t) work.data() + 63) & ~(uintptr_t) 63);
    if (ggml_graph_compute(g, &p) != GGML_STATUS_SUCCESS) { stop("compute"); }
    std::vector<float> r((size_t) n * heads * ROWS);
    for (int h = 0; h < heads; h++) for (int j = 0; j < n; j++) {
        memcpy(&r[(size_t) ROWS * (j * heads + h)], (float *) o->data + (size_t) ROWS * (h * n + j), ROWS * 4);
    }
    ggml_free(c);
    return r;
}

static void products() {
    ggml_cpu_init();
    // The numbers of all types come from one stream, so the order of this list is part of the counts.
    for (const ggml_type t : { GGML_TYPE_F32, GGML_TYPE_F16, GGML_TYPE_BF16, GGML_TYPE_Q8_0, GGML_TYPE_Q4_0, GGML_TYPE_Q5_0, GGML_TYPE_IQ4_NL }) for (const int heads : { 1, 3 }) {
        std::vector<float> f((size_t) K * ROWS * heads), x((size_t) K * COLUMNS * heads), one(K, 1.f);
        for (auto & y : f) { y = real(); }
        for (auto & y : x) { y = real(); }
        std::vector<uint8_t> w(ggml_row_size(t, K) * ROWS * heads);
        if (t == GGML_TYPE_F32) { memcpy(w.data(), f.data(), w.size()); }
        else { ggml_quantize_chunk(t, f.data(), w.data(), 0, ROWS * heads, K, one.data()); }
        for (const int threads : { 1, 3 }) {
            std::vector<float> want;
            for (const int step : { 1, 7, 16 }) {
                std::vector<float> got;
                for (int j = 0; j < COLUMNS; j += step) {
                    const auto y = product(t, w, x, heads, j, std::min(j + step, (int) COLUMNS), threads);
                    got.insert(got.end(), y.begin(), y.end());
                }
                if (step == 1) { want = got; continue; }
                long differ = 0;
                for (size_t i = 0; i < got.size(); i++) { differ += memcmp(&got[i], &want[i], 4) != 0; }
                printf("{\"type\": \"%s\", \"layout\": \"%s\", \"threads\": %d, \"columns\": %d, \"differ\": %ld, \"words\": %zu}\n",
                       ggml_type_name(t), heads > 1 ? "permuted" : "contiguous", threads, step, differ, got.size());
            }
        }
    }
}

static std::vector<float> logits(llama_model * m, int tokens, char flag, int n) {
    const int width = llama_vocab_n_tokens(llama_model_get_vocab(m));
    llama_context_params p = llama_context_default_params();
    p.n_ctx = n + 256;
    p.n_batch = p.n_ubatch = tokens;
    p.n_seq_max = 1;
    p.n_threads = p.n_threads_batch = 4;
    p.flash_attn_type = flag == 'f' ? LLAMA_FLASH_ATTN_TYPE_DISABLED : LLAMA_FLASH_ATTN_TYPE_ENABLED;
    p.swa_full = flag == 'w';
    p.kv_unified = false;
    llama_context * c = llama_init_from_model(m, p);
    if (!c) { stop("no context"); }
    std::vector<float> out((size_t) n * width);
    llama_batch b = llama_batch_init(tokens, 0, 1);
    for (int at = 0; at < n; at += b.n_tokens) {
        b.n_tokens = std::min(tokens, n - at);
        for (int j = 0; j < b.n_tokens; j++) {
            const uint64_t i = at + j;
            b.token[j] = 1000 + (i * 7919 + i / 7 * 31) % (width - 2000), b.pos[j] = i, b.n_seq_id[j] = 1, b.seq_id[j][0] = 0, b.logits[j] = 1;
        }
        if (llama_decode(c, b)) { stop("llama_decode failed"); }
        for (int j = 0; j < b.n_tokens; j++) { memcpy(&out[(size_t) (at + j) * width], llama_get_logits_ith(c, j), width * 4); }
    }
    llama_batch_free(b);
    llama_free(c);
    return out;
}

static void grid(int argc, char ** argv) {
    llama_model_params p = llama_model_default_params();
    p.n_gpu_layers = 0;
    llama_model * m = llama_model_load_from_file(argv[2], p);
    if (!m) { stop("cannot load the model"); }
    const int n = atoi(argv[3]), width = llama_vocab_n_tokens(llama_model_get_vocab(m));
    std::vector<float> want;
    for (int a = 4; a < argc; a++) {
        int tokens;
        char flag;
        if (sscanf(argv[a], "%d:%c", &tokens, &flag) != 2 || tokens < 1 || !strchr("fw-", flag)) { stop("bad shape"); }
        const std::vector<float> got = logits(m, tokens, flag, n);
        if (a == 4) { want = got; }
        long differ = 0, choices = 0;
        int first = -1;
        uint64_t hash = 1469598103934665603ull;
        for (int i = 0; i < n; i++) {
            const float * x = &want[(size_t) i * width], * y = &got[(size_t) i * width];
            for (int j = 0; j < width; j++) {
                if (!std::isfinite(y[j])) { stop("a logit is not finite"); }
                uint32_t v;
                memcpy(&v, y + j, 4);
                hash = (hash ^ v) * 1099511628211ull;
                if (memcmp(x + j, y + j, 4)) { differ++; first = first < 0 ? i : first; }
            }
            choices += std::max_element(x, x + width) - x != std::max_element(y, y + width) - y;
        }
        printf("{\"shape\": \"%s\", \"hash\": \"%016llx\", \"differ\": %ld, \"words\": %zu, \"first\": %d, \"choices\": %ld}\n",
               argv[a], (unsigned long long) hash, differ, got.size(), first, choices);
    }
    llama_model_free(m);
}

int main(int argc, char ** argv) {
    llama_log_set([](ggml_log_level l, const char * t, void *) { if (l == GGML_LOG_LEVEL_ERROR) { fputs(t, stderr); } }, nullptr);
    llama_backend_init();
    const std::string what = argc > 1 ? argv[1] : "";
    if (what == "products" && argc == 2) { products(); }
    else if (what == "grid" && argc > 5) { grid(argc, argv); }
    else if (what == "quant" && argc == 4) {
        llama_model_quantize_params p = llama_model_quantize_default_params();
        p.ftype = LLAMA_FTYPE_MOSTLY_IQ4_NL;
        p.nthread = 4;
        if (llama_model_quantize(argv[2], argv[3], &p)) { stop("quantize"); }
    }
    else { stop("usage: gaps products | gaps quant IN OUT | gaps grid MODEL N SHAPE..."); }
}
