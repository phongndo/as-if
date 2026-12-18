/* Restore a prefix in a second context and teacher-force identical
 * continuations. Only the serialized sequence crosses the boundary:
 * prompt scores are copied out separately, never fed to the reader. */
#define _GNU_SOURCE
#include "llama.h"
#include "inference_wait.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef PLAIN
#include "matrix.h"
#include "../tests/kernels/dot_text.h"
#include "../tests/kernels/fixed_text.h"
#endif
#include "../tests/kernels/ggml_text.h"

enum { width = 49152, limit = 128 };
static const size_t row = width*sizeof(float);
static const llama_state_seq_flags flags = LLAMA_STATE_SEQ_FLAGS_NONE;

static void quiet(enum ggml_log_level level, const char *s, void *data) {
    (void)data;
    if (level == GGML_LOG_LEVEL_ERROR) fputs(s, stderr);
}

static void emit(const void *p, size_t len) {
    if (fwrite(p, 1, len, stdout) != len) abort();
}

struct session {
    struct llama_context *ctx;
    struct llama_batch_ext *batch;
    llama_memory_t memory;
};

static struct session create(struct llama_model *model) {
    struct llama_context_params cp = llama_context_default_params();
    cp.n_threads = cp.n_threads_batch = 1;
    cp.n_ctx = 256;
    cp.n_batch = cp.n_ubatch = limit;
    cp.no_perf = true;
    struct llama_context *ctx = llama_init_from_model(model, cp);
    if (!ctx || llama_n_seq_max(ctx) != 1 || llama_n_ctx(ctx) != 256 ||
        llama_n_batch(ctx) != limit || llama_n_ubatch(ctx) != limit) abort();
    struct session s = {ctx, llama_batch_ext_init(ctx), llama_get_memory(ctx)};
    if (!s.batch || !s.memory) abort();
    return s;
}

static void destroy(struct session s) {
    llama_batch_ext_free(s.batch);
    llama_free(s.ctx);
}

static void positions(struct session s, int end) {
    if (llama_memory_seq_pos_min(s.memory, 0) || llama_memory_seq_pos_max(s.memory, 0) != end-1)
        abort();
}

static void process(struct session s, int mode, const llama_token *ids, int start, int n,
                    int all, float *copy) {
    int stop = start+n;
    while (start < stop) {
        int count = mode == 'S' ? 1 : stop-start;
        llama_batch_ext_clear(s.batch);
        for (int i = 0; i < count; i++) {
            llama_pos pos = start+i;
            if (llama_batch_ext_add_token(s.batch, 0, ids[pos]) != i ||
                !llama_batch_ext_set_pos(s.batch, i, &pos) ||
                !llama_batch_ext_set_output_logits(s.batch, i, all || i+1 == count)) abort();
        }
#ifndef PLAIN
        matrix_select(mode == 'S' ? '0' : mode);
#endif
        if (llama_process(s.ctx, LLAMA_PROCESS_TYPE_DECODE, s.batch)) abort();
        llama_synchronize(s.ctx);
#ifndef PLAIN
        matrix_verify(count, 0, all, 0);
#endif
        const float *data = llama_get_logits(s.ctx);
        if (!data) abort();
        for (int i = all ? 0 : count-1; i < count; i++) {
            const float *p = llama_get_logits_ith(s.ctx, i);
            if (p != data+(all ? i*width : 0)) abort();
            for (int k = 0; k < width; ++k) if (!isfinite(p[k])) abort();
            if (all || start+i+1 == stop) {
                memcpy(copy, p, row);
                copy += width;
            }
        }
        start += count;
        positions(s, start);
    }
}

struct snapshot {
    uint8_t *p;
    size_t n;
};

static struct snapshot save(struct session s, int end) {
    positions(s, end);
    size_t n = llama_state_seq_get_size_ext(s.ctx, 0, flags);
    if (n != 752u + 23052u*end) abort();
    uint8_t *p = malloc(n);
    if (!p || llama_state_seq_get_data_ext(s.ctx, p, n, 0, flags) != n) abort();
    return (struct snapshot){p, n};
}

static void equal(struct snapshot a, struct snapshot b) {
    if (a.n != b.n || memcmp(a.p, b.p, a.n)) abort();
}

static void restore(struct session s, struct snapshot prefix, int n) {
    llama_memory_clear(s.memory, true);
    if (llama_state_seq_set_data_ext(s.ctx, prefix.p, prefix.n, 0, flags) != prefix.n)
        abort();
    struct snapshot restored = save(s, n);
    equal(prefix, restored);
    free(restored.p);
}

static int top(const float *scores) {
    int best = 0;
    for (int i = 1; i < width; ++i) if (scores[i] > scores[best]) best = i;
    return best;
}

/* "A train" → " is". Change one FP16 element at a time to the observed
 * value from the other run. No caller-supplied state bytes or metadata.
 * Verify the exact mixed state on every restore. */
static void swap_one(struct session writer, struct session reader, float *scores, int cpu, int brief) {
    const llama_token t[] = {49, 4445, 314};
    struct snapshot kv[2];
    for (int side = 0; side < 2; ++side) {
        llama_memory_clear(writer.memory, true);
        process(writer, side ? '0' : 'S', t, 0, 2, 0, scores);
        kv[side] = save(writer, 2);
        if (!brief) emit(kv[side].p, kv[side].n);
    }
    if (brief) {
        /* Key array 6, position 1, FP16 component 172. Both directions,
         * then both original states again to check re-use of the reader.
         * This fast test also returns all scores and final cache bytes. */
        const size_t offset = 56+6*(12+768)+12+384+2*172;
        const uint16_t expect[] = {0xc4db,0xc4da};
        const int order[][2] = {{0,0},{0,1},{1,0},{1,1},{1,0},{0,0}};
        for (size_t test = 0; test < sizeof order/sizeof *order; ++test) {
            int side = order[test][0], mix = order[test][1];
            struct snapshot base = kv[side];
            if (memcmp(base.p+offset, expect+side, 2)) abort();
            if (mix) base.p[offset] ^= 1;
            restore(reader, base, 2);
            emit(base.p, base.n);
            if (mix) base.p[offset] ^= 1;
            process(reader, 'S', t, 2, 1, 1, scores);
            emit(scores, row);
            struct snapshot end = save(reader, 3);
            emit(end.p, end.n);
            free(end.p);
        }
    }
    for (int side = 0; !brief && side < 2; ++side) {
        struct snapshot base = kv[side], other = kv[1-side];
        if (memcmp(base.p, other.p, 56)) abort();
        for (int i = 0; i < 60; ++i) {
            (void)runnable_wait(cpu);
            size_t header = 56u + (size_t)i*(12+768);
            if (memcmp(base.p+header, other.p+header, 12)) abort();
            for (int j = 0; j < 384; ++j) {
                size_t offset = header+12+2*j;
                uint16_t a, b;
                memcpy(&a, base.p+offset, 2);
                memcpy(&b, other.p+offset, 2);
                if (a == b) continue;
                if ((a & 0x7c00) == 0x7c00 || (b & 0x7c00) == 0x7c00) abort();
                memcpy(base.p+offset, &b, 2);
                restore(reader, base, 2);
                memcpy(base.p+offset, &a, 2);
                process(reader, 'S', t, 2, 1, 1, scores);
                uint32_t item[] = {side, (uint32_t)offset, a, b, top(scores)};
                float pair[] = {scores[216], scores[4138]};
                emit(item, sizeof item);
                emit(pair, sizeof pair);
            }
        }
    }
    free(kv[0].p);
    free(kv[1].p);
    if (fflush(stdout)) abort();
}

static int supported(unsigned x) {
#ifndef PLAIN
    if (x == 'U' || x == '1' || x == '2' || x == '3') return 1;
#endif
    return x == 'S' || x == '0';
}

#include "rejected.h"

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text")) {
        if (!strcmp(argv[2], "ggml_vec_dot_bf16")) return dump_ggml_dot();
#ifndef PLAIN
        int rc = dump_dot_tile(argv[2]);
        return rc == 2 ? dump_fixed_tile(argv[2]) : rc;
#else
        return 2;
#endif
    }
    int brief = argc == 4 && !strcmp(argv[3], "--one");
    int swaps = brief || (argc == 4 && !strcmp(argv[3], "--swap"));
    int reject = argc == 4 && !strcmp(argv[3], "--reject");
    if (argc != 3 && !swaps && !reject) return 2;
    int cpu = monitor_cpu(argv[2]);
    (void)runnable_wait(cpu);
    llama_log_set(quiet, NULL);
    llama_backend_init();
#ifndef PLAIN
    matrix_init();
#endif
    struct llama_model_params mp = llama_model_default_params();
    mp.n_gpu_layers = 0;
    struct llama_model *model = llama_model_load_from_file(argv[1], mp);
    if (!model || llama_vocab_n_tokens(llama_model_get_vocab(model)) != width ||
        llama_model_n_layer(model) != 30 || llama_model_n_embd(model) != 576) abort();
    struct session writer = create(model), reader = create(model);
    float *scores = malloc(row*(limit+1)), *check = malloc(row*limit);
    if (!scores || !check) abort();
    if (swaps) swap_one(writer, reader, scores, cpu, brief);
    int status = reject ? rejection(writer, reader, scores, cpu) : 0;
    while (argc == 3) {
        uint32_t h[4];
        size_t got = fread(h, 1, sizeof h, stdin);
        if (!got && feof(stdin)) break;
        status = 2;
        if (got != sizeof h || !supported(h[0]) || !supported(h[1]) ||
            !h[2] || !h[3] || h[2] > limit || h[3] > limit) break;
        int cut = h[2], n = h[3];
        llama_token tokens[2*limit];
        size_t count = cut+n;
        if (fread(tokens, sizeof *tokens, count, stdin) != count) break;
        size_t valid = 0;
        while (valid < count && (unsigned)tokens[valid] < width) ++valid;
        if (valid != count) break;
        status = 0;

        llama_memory_clear(writer.memory, true);
        process(writer, h[0], tokens, 0, cut, 0, scores);
        struct snapshot prefix = save(writer, cut);
        restore(reader, prefix, cut);
        /* Compare restoration to continuing in place; they have
         * different graph and allocation histories. */
        process(reader, h[1], tokens, cut, n, 1, scores+width);
        process(writer, h[1], tokens, cut, n, 1, check);
        if (memcmp(scores+width, check, n*row)) abort();
        struct snapshot final = save(reader, cut+n), same = save(writer, cut+n);
        equal(final, same);
        free(same.p);
        emit(h, sizeof h);
        emit(tokens, count*sizeof *tokens);
        emit(scores, (n+1)*row);
        emit(prefix.p, prefix.n);
        emit(final.p, final.n);
        if (fflush(stdout)) abort();
        free(prefix.p);
        free(final.p);
        (void)runnable_wait(cpu);
    }
    (void)runnable_wait(cpu);
    free(check);
    free(scores);
    destroy(reader);
    destroy(writer);
    llama_model_free(model);
    llama_backend_free();
    return status;
}
