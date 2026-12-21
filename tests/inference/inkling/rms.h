// Decode-only observation of both edges of each RMS norm. Included by trace.cpp.
// GGML asks *before* executing a group of nodes. A source may be overwritten
// in place, so stop on its producer, then read the result after the norm.
// A reconnaissance decode identifies those producers without adding cuts.
// Replay the same cache in another fresh context and validate each edge again.
#pragma once
#include <map>
#include <set>

struct NormProbe {
    struct Edge {
        size_t source;
        size_t result;
    };
    struct Plan {
        std::vector<Edge> edges;
        std::set<size_t> stops;
        size_t count = 0;
    } steps[2];
    Plan *plan = nullptr;
    bool replay = false;
    std::map<ggml_tensor *, size_t> latest;
    ggml_tensor *embedding = nullptr;
    std::map<size_t, Bytes> inputs;
    FILE *file = nullptr;
    std::string label;
    size_t nodes = 0, results = 0;

    void begin(const std::string &name, int step) {
        CHECK(!plan && !file && step >= 0 && step < 2);
        plan = &steps[step];
        CHECK((plan->count != 0) == replay);
        label = name;
        nodes = results = 0;
        latest.clear();
        embedding = nullptr;
        inputs.clear();
        if (replay) {
            file = std::fopen((name + ".rms").c_str(), "wbx");
            CHECK(file);
        }
    }
    void finish() {
        CHECK(plan && plan->edges.size() == 400);
        if (replay) {
            CHECK(results == plan->edges.size() && nodes == plan->count);
            CHECK(file && std::fclose(file) == 0);
            file = nullptr;
        } else {
            plan->count = nodes;
        }
        plan = nullptr;
    }
    static Bytes read(ggml_tensor *t) {
        CHECK(t->type == GGML_TYPE_F32 && ggml_is_contiguous(t));
        CHECK(t->ne[2] == 1 && t->ne[3] == 1 && t->data && t->buffer);
        CHECK((t->ne[0] == 2304 && (t->ne[1] == 1 || t->ne[1] == 2)) ||
              (t->ne[0] == 128 && t->ne[1] == 8));
        Bytes data(ggml_nbytes(t));
        ggml_backend_tensor_get(t, data.data(), 0, data.size());
        return data;
    }
    static bool observe(ggml_tensor *t, bool ask, void *opaque) {
        auto &p = *static_cast<NormProbe *>(opaque);
        if (!p.plan)
            return false;
        auto &plan = *p.plan;
        if (ask) {
            size_t id = p.nodes++;
            if (t->op == GGML_OP_GET_ROWS && !std::strcmp(t->name, "embd")) {
                CHECK(!p.embedding);
                p.embedding = t;
            }
            if (t->op == GGML_OP_RMS_NORM) {
                auto *a = t->src[0];
                CHECK(a && ggml_are_same_shape(a, t));
                // The Metal graph starts with a copy of the CPU lookup.
                // Its source is outside the split. Capture the lookup and
                // check the still-live separate copy byte for byte below.
                if (!p.latest.count(a)) {
                    CHECK(p.embedding && a->op == GGML_OP_NONE && a->data != t->data);
                    CHECK(!std::strcmp(a->name, "MTL0#embd#0"));
                    CHECK(ggml_are_same_shape(p.embedding, a));
                    a = p.embedding;
                }
                CHECK(p.latest.count(a));
                size_t source = p.latest.at(a);
                if (!p.replay) {
                    plan.edges.push_back({source, id});
                    plan.stops.insert(source);
                    plan.stops.insert(id);
                } else {
                    CHECK(p.results < plan.edges.size());
                    auto edge = plan.edges[p.results];
                    CHECK(edge.source == source && edge.result == id);
                }
            }
            p.latest[t] = id;
            return p.replay && plan.stops.count(id);
        }
        CHECK(p.replay && p.nodes && p.latest.at(t) == p.nodes - 1);
        size_t id = p.nodes - 1;
        auto data = read(t);
        if (t->op == GGML_OP_RMS_NORM) {
            auto edge = plan.edges.at(p.results);
            CHECK(id == edge.result && p.inputs.count(edge.source));
            auto &x = p.inputs.at(edge.source);
            CHECK(x.size() == data.size());
            auto *a = t->src[0];
            if (a->data != t->data)
                CHECK(x == read(a));
            uint32_t eps;
            std::memcpy(&eps, t->op_params, sizeof eps);
            CHECK(eps == 0x358637bd);
            std::printf("rms %s %zu %zu %zu %s %s %s %s %lld %lld %d %08x\n", p.label.c_str(),
                        p.results++, edge.source, id, ggml_backend_buffer_name(a->buffer),
                        ggml_op_name(a->op), ggml_backend_buffer_name(t->buffer), t->name,
                        (long long)t->ne[0], (long long)t->ne[1], int(a->data == t->data), eps);
            for (const Bytes *v : {&x, &data})
                CHECK(std::fwrite(v->data(), 1, v->size(), p.file) == v->size());
        }
        CHECK(p.inputs.emplace(id, std::move(data)).second);
        return true;
    }
};
