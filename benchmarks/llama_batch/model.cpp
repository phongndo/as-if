// Whole models, for benchmarks/llama_batch_time.py and tests/kernels/llama_batch.py.
//
//   model grid MODEL POSITIONS SHAPE...   logits of one sequence in several batch shapes, compared as words
//   model serve MODEL THREADS             timed requests from standard input
//   model convert TYPE MODEL OUTPUT       a copy with matrices of TYPE: f16, q8_0 or q4_0
//
// A shape is KIND:TOKENS:THREADS[:CELLS]. TOKENS of the observed sequence go into each llama_decode call.
//   one        a single sequence, the default cache
//   unified    a single sequence, unified cache (lists of cells)
//   four       four sequences with the same number of tokens, unified cache
//   streams    the same with one stream per sequence
//   uneven     the three other sequences bring 1, 3 and 17 tokens per call
//   last       four sequences, the observed one is last in the batch
//   cached     the first half with 512 tokens per call, then one token per call
//   refilled   two sequences are removed after 64 tokens and the observed one fills their cells
// The first shape is the reference. One line of JSON per shape.
//
// Requests of serve, one per line. The answer is "nanoseconds waited hash": the wall time of the
// llama_decode calls, the longest time that a thread was ready but had no CPU, and a hash of the logits.
//   prompt N         N tokens in an empty cache, logits of the last one. Micro-batch: UBATCH or 512.
//   decode D N       N single tokens behind D cells, logits of each. The cells of a prompt D are used again.
// Build with -DIK for ik_llama.cpp, whose interface is older.
#include "ggml-backend.h"
#include "ggml.h"
#include "llama.h"

#include <dirent.h>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>

#ifdef IK
#define llama_model_free llama_free_model
static void clear(llama_context * c) { llama_kv_cache_clear(c); }
static void drop(llama_context * c, int sequence, int from) { llama_kv_cache_seq_rm(c, sequence, from, -1); }
#else
static void clear(llama_context * c) { llama_memory_clear(llama_get_memory(c), true); }
static void drop(llama_context * c, int sequence, int from) { llama_memory_seq_rm(llama_get_memory(c), sequence, from, -1); }
#endif

[[noreturn]] static void stop(const std::string & why) {
    fprintf(stderr, "model: %s\n", why.c_str());
    exit(2);
}

static llama_model * open_model(const char * path) {
    llama_log_set([](ggml_log_level l, const char * t, void *) { if (l == GGML_LOG_LEVEL_ERROR) { fputs(t, stderr); } }, nullptr);
    llama_backend_init();
    llama_model_params p = llama_model_default_params();
    p.n_gpu_layers = 0;
#ifdef IK
    p.repack_tensors = true; // its fastest way for prompts
    p.use_mmap = false;
#else
    ggml_backend_load_all();
#endif
    llama_model * m = llama_model_load_from_file(path, p);
    if (!m) { stop("cannot load the model"); }
    return m;
}

static llama_context * open_context(llama_model * m, int cells, int batch, int ubatch, int threads, int sequences, bool unified) {
    llama_context_params p = llama_context_default_params();
    p.n_ctx = cells * sequences;
    p.n_batch = batch;
    p.n_ubatch = ubatch;
    p.n_seq_max = sequences;
    p.n_threads = p.n_threads_batch = threads;
#ifdef IK
    (void) unified;
    p.flash_attn = true;
#else
    p.flash_attn_type = LLAMA_FLASH_ATTN_TYPE_ENABLED;
    p.kv_unified = unified;
#endif
    llama_context * c = llama_init_from_model(m, p);
    if (!c) { stop("cannot create the context"); }
    return c;
}

static int words(const llama_model * m) {
#ifdef IK
    return llama_n_vocab(m);
#else
    return llama_vocab_n_tokens(llama_model_get_vocab(m));
#endif
}

// ---------------------------------------------------------------- grid

struct shape {
    std::string text, kind;
    int tokens, threads, cells;
};

static shape parse(const char * s) {
    char kind[16];
    shape r{ s, "", 0, 0, 4096 };
    if (sscanf(s, "%15[a-z]:%d:%d:%d", kind, &r.tokens, &r.threads, &r.cells) < 3 || r.tokens < 1 || r.threads < 1) {
        stop(std::string("bad shape ") + s);
    }
    r.kind = kind;
    for (const char * k : { "one", "unified", "four", "streams", "uneven", "last", "cached", "refilled" }) {
        if (r.kind == k) { return r; }
    }
    stop(std::string("bad shape ") + s);
}

static std::vector<llama_token> text(const llama_model * m, int which, int n) {
    static const char * const lines[4] = {
        "The machine adds numbers in one fixed order. A second machine adds the same numbers in groups and prints them. ",
        "Rivers carry sand to the sea, and the sea returns some of it to the beach with every tide in winter. ",
        "def total(values):\n    result = 0.0\n    for v in values:\n        result += v * 0.5\n    return result\n",
        "In 1804 the engineer wrote: 17 pounds, 4 shillings; the bridge was finished late and is still in use. ",
    };
    std::string s;
    while ((int) s.size() < 8 * n) { s += lines[which] + std::to_string(s.size() * (which + 1)) + " "; }
    std::vector<llama_token> t(s.size() + 8);
#ifdef IK
    const int got = llama_tokenize(m, s.data(), s.size(), t.data(), t.size(), true, false);
#else
    const int got = llama_tokenize(llama_model_get_vocab(m), s.data(), s.size(), t.data(), t.size(), true, false);
#endif
    if (got < n) { stop("text too short"); }
    t.resize(n);
    return t;
}

// The logits of sequence 0, [n][vocabulary]
static std::vector<float> logits(llama_model * m, const shape & k, const std::vector<std::vector<llama_token>> & texts, int n) {
    const bool single = k.kind == "one" || k.kind == "unified" || k.kind == "cached", holes = k.kind == "refilled";
    const int  sequences = single ? 1 : 4, width = words(m);
    const int  most = k.kind == "cached" ? 512 : k.kind == "uneven" ? k.tokens + 21 : k.tokens * sequences + 3;
    llama_context * c = open_context(m, k.cells, most, most, k.threads, sequences, !(k.kind == "one" || k.kind == "cached" || k.kind == "streams"));
    llama_batch b = llama_batch_init(most, 0, 1);
    std::vector<float> out((size_t) n * width);
    int  at[4] = {};
    bool removed = false;
    while (at[0] < n) {
        const int start = at[0];
        if (holes && !removed && start >= 64) {
            drop(c, 1, -1);
            drop(c, 2, -1);
            at[1] = at[2] = n; // they do not come back
            removed = true;
        }
        int first = 0;
        b.n_tokens = 0;
        for (int i = 0; i < sequences; i++) {
            static const int uneven[4] = { 0, 1, 3, 17 };
            const int s = k.kind == "last" ? 3 - i : i;
            int count = k.tokens;
            if (k.kind == "cached") { count = start < n / 2 ? std::min(512, n / 2 - start) : 1; }
            if (s && k.kind == "uneven") { count = uneven[s]; }
            if (s && removed) { count = 3; }
            count = std::min(count, n - at[s]);
            if (s == 0) { first = b.n_tokens; }
            for (int j = 0; j < count; j++) {
                const int x = b.n_tokens++;
                b.token[x] = texts[s][at[s]];
                b.pos[x] = at[s]++;
                b.n_seq_id[x] = 1;
                b.seq_id[x][0] = s;
                b.logits[x] = s == 0;
            }
        }
        if (llama_decode(c, b)) { stop("llama_decode failed in " + k.text); }
        for (int i = start; i < at[0]; i++) {
            memcpy(&out[(size_t) i * width], llama_get_logits_ith(c, first + i - start), width * sizeof(float));
        }
    }
    llama_batch_free(b);
    llama_free(c);
    return out;
}

static int grid(int argc, char ** argv) {
    llama_model * m = open_model(argv[2]);
    const int n = atoi(argv[3]), width = words(m);
    std::vector<std::vector<llama_token>> texts;
    for (int i = 0; i < 4; i++) { texts.push_back(text(m, i, n)); }
    std::vector<float> want;
    for (int a = 4; a < argc; a++) {
        const shape k = parse(argv[a]);
        const std::vector<float> got = logits(m, k, texts, n);
        if (a == 4) { want = got; }
        long   differ = 0, choices = 0;
        int    first = -1;
        double gap = 0;
        for (int i = 0; i < n; i++) {
            const float * x = &want[(size_t) i * width], * y = &got[(size_t) i * width];
            if (!memcmp(x, y, width * sizeof(float))) { continue; }
            if (first < 0) { first = i; }
            for (int j = 0; j < width; j++) {
                if (memcmp(x + j, y + j, sizeof(float))) {
                    differ++;
                    gap = std::max(gap, (double) std::fabs(x[j] - y[j]));
                }
            }
            choices += std::max_element(x, x + width) - x != std::max_element(y, y + width) - y;
        }
        printf("{\"shape\": \"%s\", \"words\": %zu, \"differ\": %ld, \"first\": %d, \"gap\": %.6g, \"choices\": %ld}\n",
               k.text.c_str(), got.size(), differ, first, gap, choices);
        fflush(stdout);
    }
    llama_model_free(m);
    return 0;
}

// ---------------------------------------------------------------- serve

// Nanoseconds that each thread of this process was ready to run but had no CPU
static std::map<int, long long> waited() {
    std::map<int, long long> r;
    DIR * d = opendir("/proc/self/task");
    while (const dirent * e = readdir(d)) {
        const int id = atoi(e->d_name);
        if (FILE * f = id ? fopen(("/proc/self/task/" + std::to_string(id) + "/schedstat").c_str(), "r") : nullptr) {
            long long run, wait;
            if (fscanf(f, "%lld %lld", &run, &wait) == 2) { r[id] = wait; }
            fclose(f);
        }
    }
    closedir(d);
    return r;
}

struct server {
    llama_context * c;
    int width, vocabulary;
    std::vector<llama_token> tokens;
    std::vector<float> seen;
    int filled = 0; // the cache holds the first `filled` tokens, and perhaps some behind them

    explicit server(llama_model * m, int threads, int cells) : width(words(m)), vocabulary(std::min(width, 32000)) {
        const char * u = getenv("UBATCH");
        c = open_context(m, cells, cells, u ? atoi(u) : 512, threads, 1, false);
        unsigned long long s = 88172645463325252ull; // fixed tokens, the speed does not depend on them
        for (int i = 0; i < cells; i++) {
            s ^= s << 13, s ^= s >> 7, s ^= s << 17;
            tokens.push_back(s % vocabulary);
        }
    }
    void put(int from, int n, bool keep) {
        llama_batch b = llama_batch_init(n, 0, 1);
        b.n_tokens = n;
        for (int i = 0; i < n; i++) {
            b.token[i] = tokens[from + i];
            b.pos[i] = from + i;
            b.n_seq_id[i] = 1;
            b.seq_id[i][0] = 0;
            b.logits[i] = i == n - 1;
        }
        if (llama_decode(c, b)) { stop("llama_decode failed"); }
        llama_synchronize(c);
        if (keep) {
            const float * x = llama_get_logits_ith(c, n - 1);
            seen.insert(seen.end(), x, x + width);
        }
        llama_batch_free(b);
    }
    void answer(int depth, int n) { // depth < 0: a prompt
        seen.clear();
        seen.reserve((size_t) (depth < 0 ? 1 : n) * width);
        if (depth < 0 || filled != depth) {
            clear(c);
            filled = 0;
            if (depth > 0) { put(0, depth, false); }
        } else {
            drop(c, 0, depth);
        }
        const auto before = waited();
        const auto start = std::chrono::steady_clock::now();
        if (depth < 0) {
            put(0, n, true);
        } else {
            for (int i = 0; i < n; i++) { put(depth + i, 1, true); }
        }
        const long long time = std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start).count();
        filled = depth < 0 ? n : depth;
        long long most = 0;
        for (const auto & t : waited()) { most = std::max(most, t.second - (before.count(t.first) ? before.at(t.first) : 0)); }
        unsigned long long h = 1469598103934665603ull;
        for (const float x : seen) {
            unsigned v;
            memcpy(&v, &x, 4);
            h = (h ^ v) * 1099511628211ull;
        }
        printf("%lld %lld %016llx\n", time, most, h);
        fflush(stdout);
    }
};

static int serve(char ** argv) {
    llama_model * m = open_model(argv[2]);
    server s(m, atoi(argv[3]), 4096);
    printf("ready\n");
    fflush(stdout);
    char line[128];
    while (fgets(line, sizeof line, stdin)) {
        int a, b;
        if (sscanf(line, "prompt %d", &a) == 1 && a > 0 && a <= 4096) {
            s.answer(-1, a);
        } else if (sscanf(line, "decode %d %d", &a, &b) == 2 && a >= 0 && b > 0 && a + b <= 4096) {
            s.answer(a, b);
        } else {
            stop(std::string("bad request ") + line);
        }
    }
    llama_free(s.c);
    llama_model_free(m);
    return 0;
}

int main(int argc, char ** argv) {
    if (argc == 5 && !strcmp(argv[1], "convert")) {
        const std::string type = argv[2];
        llama_model_quantize_params p = llama_model_quantize_default_params();
        p.ftype = type == "f16" ? LLAMA_FTYPE_MOSTLY_F16 : type == "q8_0" ? LLAMA_FTYPE_MOSTLY_Q8_0 : LLAMA_FTYPE_MOSTLY_Q4_0;
        if (type != "f16" && type != "q8_0" && type != "q4_0") { stop("bad type " + type); }
        return llama_model_quantize(argv[3], argv[4], &p);
    }
    if (argc > 4 && !strcmp(argv[1], "grid")) { return grid(argc, argv); }
    if (argc == 4 && !strcmp(argv[1], "serve")) { return serve(argv); }
    stop("usage: model grid MODEL POSITIONS SHAPE... | model serve MODEL THREADS | model convert TYPE MODEL OUTPUT");
}
