// Optional physical pilot for ggml-org/Inkling-2-Mini-GGUF.
// Compiled against llama.cpp 1.1.1 (1579b02). No server or account needed.
#include "path.h"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ggml-backend.h>
#include <llama.h>
#include <string>
#include <vector>

#define CHECK(x)                                                                                   \
    do {                                                                                           \
        if (!(x)) {                                                                                \
            std::fprintf(stderr, "inkling check failed at line %d %s\n", __LINE__, #x);            \
            std::exit(2);                                                                          \
        }                                                                                          \
    } while (0)
using Bytes = std::vector<uint8_t>;
using Tokens = std::vector<llama_token>;
static void save(const std::string &path, const void *p, size_t n) {
    FILE *f = std::fopen(path.c_str(), "wbx");
    CHECK(f);
    CHECK(n && std::fwrite(p, 1, n, f) == n);
    CHECK(!std::fclose(f));
}
static Bytes serialize(llama_context *ctx) {
    size_t n = llama_state_seq_get_size(ctx, 0);
    CHECK(n > 0 && n < (512u << 20));
    Bytes a(n, 0x55), b(n, 0xaa);
    CHECK(llama_state_seq_get_data(ctx, a.data(), n, 0) == n);
    CHECK(llama_state_seq_get_data(ctx, b.data(), n, 0) == n);
    CHECK(a == b);
    return a;
}
static void state(llama_context *ctx, const std::string &name) {
    Bytes a = serialize(ctx);
    save(name + ".state", a.data(), a.size());
    std::printf("state %s bytes=%zu\n", name.c_str(), a.size());
}

static Tokens tokenize(const llama_vocab *voc, const std::string &s) {
    Tokens ids(128);
    int count = llama_tokenize(voc, s.c_str(), s.size(), ids.data(), ids.size(), true, false);
    CHECK(count > 1 && count <= 64);
    ids.resize(count);
    return ids;
}
// The last 'outputs' positions are observable. The remaining positions
// must still affect the sequence state.
static void decode(llama_context *ctx, const Tokens &ids, int start, int end, int outputs) {
    auto *batch = llama_batch_ext_init(ctx);
    CHECK(batch);
    for (int i = start; i < end; i++) {
        int j = llama_batch_ext_add_token(batch, 0, ids[i]);
        CHECK(j == i - start);
        llama_pos pos = i;
        CHECK(llama_batch_ext_set_pos(batch, j, &pos));
        CHECK(llama_batch_ext_set_output_logits(batch, j, i >= end - outputs));
    }
    int code = llama_process(ctx, LLAMA_PROCESS_TYPE_DECODE, batch);
    CHECK(code == 0);
    llama_synchronize(ctx);
    llama_batch_ext_free(batch);
    CHECK(llama_memory_seq_pos_max(llama_get_memory(ctx), 0) == end - 1);
}
static int logits(llama_context *ctx, int n, int row, const std::string &name) {
    const float *out = llama_get_logits_ith(ctx, row);
    CHECK(out);
    int finite = 0;
    for (int i = 0; i < n; i++) {
        CHECK(std::isfinite(out[i]) || (std::isinf(out[i]) && out[i] < 0));
        finite += std::isfinite(out[i]);
    }
    CHECK(finite >= 200058);
    auto top = std::max_element(out, out + n);
    std::printf("output %s count=%d finite=%d top=%td value=%a\n", name.c_str(), n, finite,
                top - out, *top);
    save(name + ".f32", out, n * sizeof(float));
    return int(top - out);
}
static void run(llama_model *model, llama_context_params cfg, const Tokens &ids, int n, int chunk,
                bool all, const std::string &tag) {
    llama_context *ctx = llama_init_from_model(model, cfg);
    CHECK(ctx);
    std::printf("run %s context=%u batch=%u ubatch=%u threads=%d/%d\n", tag.c_str(),
                llama_n_ctx(ctx), llama_n_batch(ctx), llama_n_ubatch(ctx), llama_n_threads(ctx),
                llama_n_threads_batch(ctx));
    const int len = ids.size() - 2;
    for (int s = 0; s < len; s += chunk) {
        int e = std::min(s + chunk, len);
        decode(ctx, ids, s, e, all ? e - s : (e == len));
        if (all) {
            for (int i = s; i < e - 1; i++)
                logits(ctx, n, i - s, tag + "-q" + std::to_string(i));
        }
    }
    logits(ctx, n, -1, tag + "-p");
    state(ctx, tag + "-p");
    for (int i = 0; i < 2; i++) {
        decode(ctx, ids, len + i, len + i + 1, 1);
        logits(ctx, n, -1, tag + "-d" + std::to_string(i));
    }
    state(ctx, tag + "-d1");
    llama_free(ctx);
}

static Bytes load_bytes(const std::string &file) {
    auto *f = fopen(file.c_str(), "rb");
    CHECK(f);
    CHECK(fseek(f, 0, SEEK_END) == 0);
    auto n = ftell(f);
    CHECK(n > 0 && n < (512L << 20));
    rewind(f);
    Bytes bytes(n);
    CHECK(fread(bytes.data(), 1, n, f) == size_t(n));
    CHECK(!fclose(f));
    return bytes;
}
// Decode-only layer observations. Use semantic names, since the two
// schedulers disagree on node ordinals. Check the complete Cartesian
// product of roles and physical slots independently for every step.
struct LayerProbe {
    static constexpr const char *roles[] = {"Qcur",
                                            "Kcur",
                                            "Vcur",
                                            "kq",
                                            "kq_soft_max",
                                            "kqv",
                                            "ffn_inp",
                                            "ffn_moe_logits",
                                            "ffn_moe_probs_biased",
                                            "ffn_moe_argsort",
                                            "ffn_moe_gate_up",
                                            "ffn_moe_situ",
                                            "ffn_moe_down",
                                            "ffn_out",
                                            "l_out"};
    static constexpr size_t count = sizeof roles / sizeof roles[0];
    static constexpr unsigned full = (1u << count) - 1;
    unsigned mask = full;
    bool read = true;
    bool active = false;
    bool seen[count][48]{};
    FILE *stream = nullptr;
    std::string label;

    void begin(const std::string &name) {
        CHECK(!active && !stream);
        active = true;
        label = name;
        std::printf("observe %s mask=%u read=%d\n", name.c_str(), mask, int(read));
        if (read) {
            stream = std::fopen((name + ".layers").c_str(), "wbx");
            CHECK(stream);
        }
        std::memset(seen, 0, sizeof seen);
    }
    void finish() {
        CHECK(active);
        if (read)
            CHECK(stream && std::fclose(stream) == 0);
        active = false;
        stream = nullptr;
        for (size_t i = 0; i < count; ++i)
            for (int j = 0; j < 48; ++j)
                if (seen[i][j] != bool(mask & (1u << i))) {
                    std::fprintf(stderr, "bad coverage for %s-%d\n", roles[i], j);
                    CHECK(false);
                }
    }
    static bool observe(ggml_tensor *t, bool ask, void *opaque) {
        auto &p = *static_cast<LayerProbe *>(opaque);
        if (!p.active)
            return false;
        const char *dash = std::strrchr(t->name, '-');
        if (!dash || !dash[1] || dash[1] < '0' || dash[1] > '9')
            return false;
        char *end;
        long slot = std::strtol(dash + 1, &end, 10);
        if (*end || slot < 0 || slot >= 48)
            return false;
        size_t i = 0;
        size_t n = dash - t->name;
        while (i < count && (std::strlen(roles[i]) != n || std::strncmp(roles[i], t->name, n)))
            ++i;
        if (i == count || !(p.mask & (1u << i)))
            return false;
        if (ask)
            return true;
        CHECK(!p.seen[i][slot] && ggml_is_contiguous(t));
        CHECK(t->type ==
              (!std::strcmp(roles[i], "ffn_moe_argsort") ? GGML_TYPE_I32 : GGML_TYPE_F32));
        p.seen[i][slot] = true;
        if (!p.read)
            return true;
        // Stopping at ARGSORT can disable fused top-k on Metal. The
        // consumed IDs are still live here for a second expert projection.
        if (!std::strcmp(roles[i], "ffn_moe_gate_up")) {
            auto *top = t->src[2];
            CHECK(t->op == GGML_OP_MUL_MAT_ID && top && top->type == GGML_TYPE_I32);
            CHECK(top->ne[0] == 8 && ggml_nelements(top) == 8 && top->nb[0] == 4);
            CHECK(top->name == std::string("ffn_moe_topk-") + std::to_string(slot));
            int32_t ids[8];
            ggml_backend_tensor_get(top, ids, 0, sizeof ids);
            std::printf("route %s %ld", p.label.c_str(), slot);
            for (int j = 0; j < 8; ++j) {
                CHECK(0 <= ids[j] && ids[j] < 128);
                CHECK(std::find(ids, ids + j, ids[j]) == ids + j);
                std::printf(" %d", ids[j]);
            }
            std::puts("");
        }
        const size_t bytes = ggml_nbytes(t);
        CHECK(bytes && bytes <= (1u << 20));
        Bytes data(bytes);
        ggml_backend_tensor_get(t, data.data(), 0, bytes);
        CHECK(std::fwrite(data.data(), 1, bytes, p.stream) == bytes);
        std::printf("layer %s %s %s %s %lld %lld %lld %lld %s\n", p.label.c_str(), t->name,
                    ggml_op_desc(t), ggml_type_name(t->type), (long long)t->ne[0],
                    (long long)t->ne[1], (long long)t->ne[2], (long long)t->ne[3],
                    ggml_backend_buffer_name(t->buffer));
        return true;
    }
};

// Stop on the producer of each activation. The two projections
// consume the post-norm vector and the selected expert products.
// Reading an input buffer after its last consumer risks stale data.
struct ExpertProbe {
    std::string label;
    static constexpr int slots[] = {6, 24, 36};
    ggml_tensor *input = nullptr, *route = nullptr;
    int hits = 0;
    void begin(const std::string &s) {
        CHECK(label.empty());
        label = s;
        hits = 0;
    }
    void finish() {
        CHECK(hits == 12 && !label.empty());
        label.clear();
    }
    static bool observe(ggml_tensor *t, bool ask, void *opaque) {
        auto &p = *static_cast<ExpertProbe *>(opaque);
        if (p.label.empty())
            return false;
        bool input = t->op == GGML_OP_MUL && t->src[1] &&
                     !std::strcmp(t->src[1]->name, "blk.6.ffn_norm.weight");
        if (!input && std::strncmp(t->name, "ffn_moe_", 8))
            return false;
        int index = -1;
        const char *roles[] = {"norm", "ffn_moe_gate_up", "ffn_moe_situ", "ffn_moe_down"};
        const char *source = input && t->src[0] ? t->src[0]->name : t->name;
        for (int i = 0; i < 12; ++i) {
            if (std::string(roles[i % 4]) + "-" + std::to_string(slots[i / 4]) == source)
                index = i;
        }
        CHECK(!input || (index >= 0 && index % 4 == 0));
        if (ask || index < 0)
            return index >= 0;
        CHECK(index == p.hits++);
        int slot = slots[index / 4], role = index % 4;
        CHECK(t->type == GGML_TYPE_F32 && ggml_is_contiguous(t));
        CHECK(t->ne[0] == (role == 2 ? 1152 : 2304) && t->ne[1] == (input ? 1 : 8));
        CHECK(t->ne[2] == 1 && t->ne[3] == 1);
        std::string name = p.label + "-" + std::to_string(slot) + "-";
        if (role % 2 == 0) {
            CHECK(t->op == GGML_OP_MUL);
            p.input = t;
        } else {
            auto *w = t->src[0], *x = t->src[1], *ids = t->src[2];
            CHECK(t->op == GGML_OP_MUL_MAT_ID && w && x && ids);
            CHECK(w->type == GGML_TYPE_NVFP4 && w->ne[0] == (role == 1 ? 2304 : 1152));
            CHECK(w->ne[1] == 2304 && w->ne[2] == 128 && w->ne[3] == 1);
            CHECK(!std::strcmp(w->name, role == 1 ? "blk.6.ffn_gate_up_exps.weight"
                                                  : "blk.6.ffn_down_exps.weight"));
            CHECK(x->type == GGML_TYPE_F32 && ggml_is_contiguous(x));
            CHECK(x->ne[0] == w->ne[0] && ggml_nelements(x) == ggml_nelements(p.input));
            CHECK(x->data == p.input->data);
            if (role == 1) {
                CHECK(x->op == GGML_OP_RESHAPE && x->src[0] == p.input);
                CHECK(ids->type == GGML_TYPE_I32 && ids->ne[0] == 8 && ids->nb[0] == 4 &&
                      ggml_nelements(ids) == 8);
                CHECK(ids->name == std::string("ffn_moe_topk-") + std::to_string(slot));
                int32_t used[8];
                ggml_backend_tensor_get(ids, used, 0, sizeof used);
                for (int i = 0; i < 8; ++i) {
                    CHECK(0 <= used[i] && used[i] < 128);
                    CHECK(std::find(used, used + i, used[i]) == used + i);
                }
                save(name + "route.i32", used, sizeof used);
                p.route = ids;
            } else {
                CHECK(x == p.input && ids == p.route);
                p.route = nullptr;
            }
            p.input = nullptr;
        }
        Bytes raw(ggml_nbytes(t));
        ggml_backend_tensor_get(t, raw.data(), 0, raw.size());
        save(name + roles[role] + ".f32", raw.data(), raw.size());
        std::printf("expert %s %d %s %s %zu\n", p.label.c_str(), slot, roles[role],
                    ggml_backend_buffer_name(t->buffer), raw.size());
        return true;
    }
};

// Record both sides of one Q8_0 projection. The same matrix is
// revisited, so match its exact input edge on the first visit to slot 10.
struct Projection {
    std::string label;
    ggml_tensor *input = nullptr;
    int hits = 0;
    void begin(const std::string &s) {
        label = s;
        input = nullptr;
        hits = 0;
    }
    void finish() {
        CHECK(hits == 2);
        label.clear();
    }
    static bool observe(ggml_tensor *t, bool ask, void *opaque) {
        auto &p = *static_cast<Projection *>(opaque);
        if (p.label.empty())
            return false;
        bool gate =
            t->op == GGML_OP_MUL && t->src[0] && !std::strcmp(t->src[0]->name, "kqv_out-10");
        bool product = t->op == GGML_OP_MUL_MAT && p.input && t->src[1] == p.input;
        if (ask)
            return gate || product;
        CHECK(gate != product && p.hits == (gate ? 0 : 1));
        CHECK(t->type == GGML_TYPE_F32 && ggml_is_contiguous(t));
        CHECK(ggml_nelements(t) == (gate ? 3072 : 2304));
        if (gate)
            p.input = t;
        else {
            CHECK(t->src[0] && !std::strcmp(t->src[0]->name, "blk.10.attn_output.weight"));
            CHECK(t->src[0]->type == GGML_TYPE_Q8_0);
            std::printf("projection %s %s %s %s\n", p.label.c_str(), t->src[0]->name,
                        ggml_type_name(t->src[0]->type),
                        ggml_backend_buffer_name(t->src[0]->buffer));
        }
        Bytes raw(ggml_nbytes(t));
        ggml_backend_tensor_get(t, raw.data(), 0, raw.size());
        save(p.label + (gate ? "-gate.f32" : "-project.f32"), raw.data(), raw.size());
        ++p.hits;
        return true;
    }
};
#include "rms.h"
static int continue_from(llama_model *m, llama_context_params cfg, const Tokens &ids, int n,
                         const Bytes &data, const std::string &label, bool keep, bool greedy,
                         int first = 0) {
    auto *ctx = llama_init_from_model(m, cfg);
    CHECK(ctx);
    CHECK(first == 0 || first == 1);
    const int len = ids.size() - 2;
    CHECK(llama_state_seq_set_data(ctx, data.data(), data.size(), 0) == data.size());
    CHECK(llama_memory_seq_pos_max(llama_get_memory(ctx), 0) == len + first - 1);
    CHECK(data == serialize(ctx));
    if (keep)
        save(label + (first ? "-d0.state" : "-reload.state"), data.data(), data.size());
    int id = -1;
    for (int i = first; i < 2; i++) {
        auto *norm = cfg.cb_eval == NormProbe::observe
                         ? static_cast<NormProbe *>(cfg.cb_eval_user_data)
                         : nullptr;
        if (norm)
            norm->begin(label + "-d" + std::to_string(i), i);
        auto *probe = cfg.cb_eval == LayerProbe::observe
                          ? static_cast<LayerProbe *>(cfg.cb_eval_user_data)
                          : nullptr;
        auto *expert = cfg.cb_eval == ExpertProbe::observe
                           ? static_cast<ExpertProbe *>(cfg.cb_eval_user_data)
                           : nullptr;
        if (expert)
            expert->begin(label + "-d" + std::to_string(i));
        auto *projection = cfg.cb_eval == Projection::observe
                               ? static_cast<Projection *>(cfg.cb_eval_user_data)
                               : nullptr;
        if (projection)
            projection->begin(label + "-d" + std::to_string(i));
        if (probe)
            probe->begin(label + "-d" + std::to_string(i));
        decode(ctx, ids, len + i, len + i + 1, 1);
        id = logits(ctx, n, -1, label + "-d" + std::to_string(i));
        if (norm)
            norm->finish();
        if (expert)
            expert->finish();
        if (projection)
            projection->finish();
        if (probe)
            probe->finish();
        if (greedy && i == 0)
            CHECK(id == ids[len + 1]);
        if (keep)
            state(ctx, label + "-d" + std::to_string(i));
    }
    llama_free(ctx);
    return id;
}
static void resume(llama_model *m, llama_context_params cfg, const Tokens &ids, int n,
                   const std::string &path, const std::string &label) {
    continue_from(m, cfg, ids, n, load_bytes(path), label, true, false);
}
// A synthetic intervention from the CPU prefix to that same prefix with
// Metal V payloads. Teacher-force '/' then '7'. Verify that '7' would
// also be chosen greedily. Re-evaluate the final pair in reverse order.
static void walk(llama_model *m, llama_context_params cfg, const Tokens &ids, int n,
                 const std::string &dir) {
    Bytes a = load_bytes(dir + "/mix0.state"), b = load_bytes(dir + "/mix2.state");
    inkling::Path path(a, b);
    CHECK(path.at(0) == a && path.at(path.size()) == b);
    int index = 0;
    auto probe = [&](int64_t step, const std::string &label, bool keep) {
        std::printf("step %s %lld of %lld\n", label.c_str(), (long long)step,
                    (long long)path.size());
        int id = continue_from(m, cfg, ids, n, path.at(step), label, keep, true);
        CHECK(id == 198 || id == 68014);
        return id == 198;
    };
    int64_t i = inkling::boundary(
        path.size(), [&](int64_t s) { return probe(s, "probe" + std::to_string(index++), false); });
    CHECK(!probe(i + 1, "right", true));
    CHECK(probe(i, "left", true));
}
static const char *graph;
static int rec;
static bool capture;
static int captured;
// Ordinals vary across schedulers. In the first CPU trace, ordinal 19
// was a zero-length copy while Metal put a nonempty projection there.
static bool wanted(const ggml_tensor *t) {
    if (t->type != GGML_TYPE_F32 || !ggml_is_contiguous(t))
        return false;
    auto eq = [](const ggml_tensor *a, const char *name) {
        return a && !std::strcmp(a->name, name);
    };
    switch (t->op) {
    case GGML_OP_GET_ROWS:
        return eq(t, "embd") || eq(t, "result_norm");
    case GGML_OP_RMS_NORM:
        return eq(t, "norm") ||
               (eq(t, "norm-0") && t->src[0] && eq(t->src[0]->src[1], "token_embd_norm.weight"));
    case GGML_OP_MUL:
        return eq(t->src[1], "token_embd_norm.weight") || eq(t->src[1], "blk.0.attn_norm.weight") ||
               eq(t->src[1], "output_norm.weight") ||
               (t->src[1] && std::strstr(t->src[1]->name, ".ffn_norm.weight"));
    case GGML_OP_MUL_MAT:
        return eq(t->src[0], "blk.0.attn_k.weight") || eq(t->src[0], "output.weight");
    case GGML_OP_SCALE:
    case GGML_OP_UNARY:
        return t->ne[0] == 201024;
    default:
        return false;
    }
}
static bool record(ggml_tensor *t, bool ask, void *) {
    if (ask) {
        if (graph && rec < 30000) {
            std::printf("node %s %d %s %s %s %lld %lld %lld %lld %s %s %s\n", graph, rec++,
                        ggml_op_desc(t), ggml_type_name(t->type), t->name, (long long)t->ne[0],
                        (long long)t->ne[1], (long long)t->ne[2], (long long)t->ne[3],
                        t->src[0] ? t->src[0]->name : ".", t->src[1] ? t->src[1]->name : ".",
                        t->buffer ? ggml_backend_buffer_name(t->buffer) : "null");
        }
        return graph && capture && wanted(t);
    }
    CHECK(graph && capture && wanted(t) && t->ne[2] == 1 && t->ne[3] == 1);
    ++captured;
    // Save the full rows up to and including the router inputs. Save
    // only the final requested row of the 201024-wide output projection.
    size_t total = ggml_nbytes(t);
    CHECK(total > 0 && total <= (32u << 20));
    size_t size = t->ne[0] == 201024 ? 4 * t->ne[0] : total;
    Bytes raw(size);
    ggml_backend_tensor_get(t, raw.data(), total - size, size);
    save(std::string(graph) + "-node" + std::to_string(rec - 1) + ".f32", raw.data(), size);
    return true;
}
static void inspect(llama_model *m, llama_context_params cfg, const Tokens &ids, int n,
                    const char *label, bool all) {
    cfg.cb_eval = record;
    auto *ctx = llama_init_from_model(m, cfg);
    CHECK(ctx);
    graph = label;
    rec = 0;
    captured = 0;
    decode(ctx, ids, 0, ids.size() - 2, all ? int(ids.size()) - 2 : 1);
    CHECK(rec > 0 && rec < 30000 && captured == (capture ? 61 : 0));
    graph = nullptr;
    logits(ctx, n, -1, std::string(label) + "-p");
    state(ctx, std::string(label) + "-p");
    llama_free(ctx);
}
static void show(const llama_vocab *v, int id) {
    char text[512] = {};
    int len = llama_token_to_piece(v, id, text, sizeof text, 0, true);
    CHECK(len > 0 && len < int(sizeof text));
    std::printf("piece %d ", id);
    for (int i = 0; i < len; i++)
        std::printf("%02x", (unsigned char)text[i]);
    std::puts("");
}

int main(int argc, char **argv) {
    CHECK(argc >= 4);
    setvbuf(stdout, nullptr, _IOLBF, 0);
    static_assert(sizeof(float) == 4 && sizeof(llama_token) == 4);
    bool gpu = !std::strcmp(argv[2], "metal");
    CHECK(gpu || !std::strcmp(argv[2], "cpu"));
    ggml_backend_load_all();
    llama_backend_init();
    for (size_t i = 0; i < ggml_backend_dev_count(); i++) {
        auto dev = ggml_backend_dev_get(i);
        std::printf("device %s %s\n", ggml_backend_dev_name(dev),
                    ggml_backend_dev_description(dev));
    }
    CHECK(!gpu || llama_supports_gpu_offload());
    auto mp = llama_model_default_params();
    mp.n_gpu_layers = gpu ? 99 : 0;
    mp.check_tensors = true;
    llama_model *m = llama_model_load_from_file(argv[1], mp);
    CHECK(m);
    const auto *v = llama_model_get_vocab(m);
    CHECK(v);
    int n = llama_vocab_n_tokens(v);
    std::printf("model params=%llu size=%llu layers=%d dim=%d vocab=%d\n",
                (unsigned long long)llama_model_n_params(m),
                (unsigned long long)llama_model_size(m), llama_model_n_layer(m),
                llama_model_n_embd(m), n);
    for (auto k : {"general.architecture", "general.name", "inkling2_loop.block_count",
                   "inkling2_loop.expert_count", "inkling2_loop.expert_used_count"}) {
        char s[256] = {};
        int len = llama_model_meta_val_str(m, k, s, sizeof s);
        std::printf("meta %s len=%d val=%s\n", k, len, s);
    }
    CHECK(llama_model_n_embd(m) == 2304 && n >= 200058);
    auto cfg = llama_context_default_params();
    cfg.n_ctx = 512;
    cfg.n_batch = 64;
    cfg.n_ubatch = 64;
    cfg.n_seq_max = 1;
    cfg.n_threads = 1;
    cfg.n_threads_batch = 1;
    cfg.offload_kqv = gpu;
    cfg.op_offload = gpu;
    cfg.type_k = GGML_TYPE_F16;
    cfg.type_v = GGML_TYPE_F16;
    cfg.flash_attn_type = LLAMA_FLASH_ATTN_TYPE_DISABLED;
    auto ids = tokenize(v, "Reduce 35/49 to its simplest form.\nAnswer: 5/7");
    CHECK(ids.size() >= 6);
    std::printf("ids");
    for (auto i : ids)
        std::printf(" %d", i);
    std::puts("");
    save("tokens.i32", ids.data(), 4 * ids.size());
    for (int id : {14, 22, 198, 68014})
        show(v, id);
    CHECK(ids.size() == 18 && ids[16] == 14 && ids[17] == 22);
    const std::string mode = argv[3];
    if (mode == "base" && argc == 4) {
        run(m, cfg, ids, n, 64, false, "last");
        run(m, cfg, ids, n, 64, false, "repeat");
        run(m, cfg, ids, n, 64, true, "all");
        run(m, cfg, ids, n, 1, false, "serial");
        run(m, cfg, ids, n, 3, false, "split");
    } else if (mode == "swap" && argc == 5) {
        run(m, cfg, ids, n, 64, true, "all");
        run(m, cfg, ids, n, 64, false, "last");
        inspect(m, cfg, ids, n, "listlast", false);
        inspect(m, cfg, ids, n, "listall", true);
        resume(m, cfg, ids, n, "last-p.state", "same");
        resume(m, cfg, ids, n, argv[4], "other");
        cfg.n_outputs_max_per_seq = 64;
        run(m, cfg, ids, n, 64, false, "wide");
        run(m, cfg, ids, n, 64, true, "wideall");
    } else if (mode == "capture" && argc == 4) {
        run(m, cfg, ids, n, 64, true, "all");
        run(m, cfg, ids, n, 64, false, "last");
        capture = true;
        inspect(m, cfg, ids, n, "taplast", false);
        inspect(m, cfg, ids, n, "tapall", true);
    } else if (mode == "width" && argc == 4) {
        cfg.n_outputs_max_per_seq = 64;
        for (int outputs = 1; outputs <= 16; outputs++) {
            auto *ctx = llama_init_from_model(m, cfg);
            CHECK(ctx);
            decode(ctx, ids, 0, 16, outputs);
            auto label = "width" + std::to_string(outputs);
            logits(ctx, n, -1, label);
            state(ctx, label);
            llama_free(ctx);
        }
    } else if (mode == "rms" && argc == 5) {
        resume(m, cfg, ids, n, argv[4], "plain");
        NormProbe inspection;
        cfg.cb_eval = NormProbe::observe;
        cfg.cb_eval_user_data = &inspection;
        resume(m, cfg, ids, n, argv[4], "plan");
        inspection.replay = true;
        resume(m, cfg, ids, n, argv[4], "tap");
    } else if (mode == "experts" && argc == 6) {
        ExpertProbe inspection;
        cfg.cb_eval = ExpertProbe::observe;
        cfg.cb_eval_user_data = &inspection;
        for (const auto *side : {"left", "right"})
            resume(m, cfg, ids, n, std::string(argv[4]) + "/" + side + "-reload.state", side);
        resume(m, cfg, ids, n, argv[5], "donor");
    } else if (mode == "projection" && argc == 7) {
        Projection inspection;
        cfg.cb_eval = Projection::observe;
        cfg.cb_eval_user_data = &inspection;
        for (const auto *side : {"left", "right"})
            resume(m, cfg, ids, n, std::string(argv[4]) + "/" + side + "-reload.state", side);
        resume(m, cfg, ids, n, argv[5], "donor");
        resume(m, cfg, ids, n, argv[6], "edit");
    } else if (mode == "survey" && argc == 5) {
        // Separately test an inert callback, every singleton class of
        // graph cuts and all cuts together, without copying the tensors.
        const std::string path = std::string(argv[4]) + "/left-reload.state";
        resume(m, cfg, ids, n, path, "plain");
        LayerProbe probe;
        probe.read = false;
        cfg.cb_eval = LayerProbe::observe;
        cfg.cb_eval_user_data = &probe;
        probe.mask = 0;
        resume(m, cfg, ids, n, path, "inert");
        for (size_t i = 0; i < LayerProbe::count; ++i) {
            probe.mask = 1u << i;
            resume(m, cfg, ids, n, path, LayerProbe::roles[i]);
        }
        probe.mask = LayerProbe::full;
        resume(m, cfg, ids, n, path, "cuts");
    } else if (mode == "layers" && (argc == 5 || argc == 6)) {
        LayerProbe probe;
        if (argc == 6) {
            char *end;
            unsigned long mask = std::strtoul(argv[5], &end, 0);
            CHECK(!*end && mask > 0 && mask <= LayerProbe::full);
            probe.mask = unsigned(mask);
        }
        cfg.cb_eval = LayerProbe::observe;
        cfg.cb_eval_user_data = &probe;
        for (const auto *side : {"left", "right"})
            resume(m, cfg, ids, n, std::string(argv[4]) + "/" + side + "-reload.state", side);
    } else if (mode == "walk" && argc == 5) {
        walk(m, cfg, ids, n, argv[4]);
    } else if (mode == "carry" && argc == 5) {
        // Resume *after* the slash. Feed just the final 7. Re-evaluate
        // both endpoints in reverse order in fresh contexts.
        for (int i = 0; i < 18; ++i) {
            int mask = i < 16 ? i : i == 16 ? 15 : 0;
            auto base = "carry" + std::to_string(mask);
            auto path = std::string(argv[4]) + "/" + base + ".state";
            continue_from(m, cfg, ids, n, load_bytes(path), i < 16 ? base : base + "-repeat", true,
                          false, 1);
        }
    } else if (mode == "mix" && argc == 5) {
        for (int mask = 0; mask < 8; mask++) {
            auto label = "mix" + std::to_string(mask);
            resume(m, cfg, ids, n, std::string(argv[4]) + "/" + label + ".state", label);
        }
    } else {
        CHECK(false);
    }
    llama_model_free(m);
    llama_backend_free();
    std::puts("pilot complete");
}
