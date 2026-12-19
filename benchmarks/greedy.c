/* Fixed SmolLM2 experiment. Every generated ID has a logit row and a KV
 * entry, including the last or terminal token. A diagnostic second context
 * checks all proposals, including the branches removed after rejection. */
#define _GNU_SOURCE
#include "clock.h"
#include "inference_wait.h"
#include "llama.h"
#include "../experiments/greedy/verify.h"
#include <math.h>
#include <string.h>
#ifndef PLAIN
#include "matrix.h"
#ifdef AS_IF_TEAM
#include "pool.h"
static int workers;
#else
#include "../tests/kernels/dot_text.h"
#endif
#include "../tests/kernels/fixed_text.h"
#endif
#include "../tests/kernels/ggml_text.h"

enum { vocab = 49152, capacity = 256, batch_max = 128, text_max = 16384 };
enum { raw = 0, chat = 1, ids = 2 };
static const size_t stride = vocab * sizeof(float);
static const llama_state_seq_flags flags = LLAMA_STATE_SEQ_FLAGS_NONE;
static uint8_t terminal[vocab];
static const struct llama_vocab *dictionary;
static const char *template;
static int cpu;
_Static_assert(sizeof(llama_token) == 4 && sizeof(float) == 4, "wire format");

extern int simple_draft(int32_t *, int, int, uint16_t, uint16_t);

static void quiet(enum ggml_log_level level, const char *s, void *opaque) {
    (void)opaque;
    if (level == GGML_LOG_LEVEL_ERROR) fputs(s, stderr);
}

static void fail(const char *where, int position) {
    fprintf(stderr, "greedy: %s (position %d)\n", where, position);
    exit(1);
}

static void emit(const void *p, size_t bytes) {
    if (fwrite(p, 1, bytes, stdout) != bytes) abort();
}

static void read_bytes(void *p, size_t bytes) {
    if (fread(p, 1, bytes, stdin) != bytes) exit(2);
}

struct context {
    struct llama_context *ctx;
    struct llama_batch_ext *batch;
    llama_memory_t mem;
};

static struct context create(struct llama_model *model) {
    struct llama_context_params cp = llama_context_default_params();
#ifdef AS_IF_TEAM
    cp.n_threads = cp.n_threads_batch = workers;
#else
    cp.n_threads = cp.n_threads_batch = 1;
#endif
    cp.n_ctx = capacity;
    cp.n_batch = cp.n_ubatch = batch_max;
    cp.no_perf = true;
    struct llama_context *ctx = llama_init_from_model(model, cp);
    if (!ctx || llama_n_ctx(ctx) != capacity || llama_n_batch(ctx) != batch_max ||
        llama_n_ubatch(ctx) != batch_max || llama_n_seq_max(ctx) != 1) abort();
#ifdef AS_IF_TEAM
    pool_attach(ctx);
#endif
    struct context s = {ctx, llama_batch_ext_init(ctx), llama_get_memory(ctx)};
    if (!s.batch || !s.mem) abort();
    return s;
}

static void destroy(struct context s) {
    llama_batch_ext_free(s.batch);
    llama_free(s.ctx);
}

static void positions(struct context s, int end) {
    if (llama_memory_seq_pos_min(s.mem, 0) != 0 ||
        llama_memory_seq_pos_max(s.mem, 0) != end-1) fail("KV positions", end);
}

static const float *evaluate(struct context s, int mode, const llama_token *t,
                             int start, int n, bool all) {
    if (n < 1 || n > batch_max || start < 0 || start+n > capacity) abort();
    llama_batch_ext_clear(s.batch);
    for (int i = 0; i < n; ++i) {
        llama_pos p = start+i;
        if ((unsigned)t[i] >= vocab || llama_batch_ext_add_token(s.batch, 0, t[i]) != i ||
            !llama_batch_ext_set_pos(s.batch, i, &p) ||
            !llama_batch_ext_set_output_logits(s.batch, i, all || i == n-1)) abort();
    }
#ifndef PLAIN
    matrix_select(mode == 'S' ? '0' : mode);
#else
    if (mode != 'S' && mode != '0') abort();
#endif
    if (llama_process(s.ctx, LLAMA_PROCESS_TYPE_DECODE, s.batch)) fail("decode", start);
    llama_synchronize(s.ctx);
#ifndef PLAIN
    matrix_verify(n, 0, all, 0);
#endif
    positions(s, start+n);
    const float *out = llama_get_logits(s.ctx);
    if (!out) abort();
    for (int i = all ? 0 : n-1; i < n; ++i)
        if (llama_get_logits_ith(s.ctx, i) != out + (all ? i*vocab : 0))
            fail("logit offset", start+i);
    return out;
}

struct state {
    uint8_t *bytes;
    size_t size;
};

static struct state snapshot(struct context s) {
    llama_synchronize(s.ctx);
    size_t len = llama_state_seq_get_size_ext(s.ctx, 0, flags);
    if (!len || len > 16*1024*1024) abort();
    uint8_t *p = malloc(len);
    if (!p || llama_state_seq_get_data_ext(s.ctx, p, len, 0, flags) != len) abort();
    return (struct state){p, len};
}

struct audit {
    struct context shadow;
    uint64_t rows, bytes, compares, restores;
};

static void same_state(struct audit *a, struct context s, struct state ref, int end) {
    positions(s, end);
    struct state got = snapshot(s);
    if (got.size != ref.size) fail("KV size", end);
    if (memcmp(got.bytes, ref.bytes, got.size)) {
        size_t i = 0;
        while (got.bytes[i] == ref.bytes[i]) ++i;
        fprintf(stderr, "KV byte %zu: %02x expected %02x\n", i, got.bytes[i], ref.bytes[i]);
        fail("KV mismatch", end);
    }
    a->bytes += got.size;
    ++a->compares;
    free(got.bytes);
}

static int32_t scalar(const float *row) {
    int32_t best = 0;
    for (int i = 1; i < vocab; ++i) if (row[i] > row[best]) best = i;
    return best;
}

static int32_t choose(const float *row) {
#ifdef PLAIN
    return scalar(row);
#else
    return greedy_max(row, vocab);
#endif
}

static void check_finite(const float *out, int n) {
    for (int i = 0; i < n*vocab; ++i)
        if (!isfinite(out[i])) fail("nonfinite score", i/vocab);
}

/* The serial context advances through the entire proposal. Save the
 * independent cutoff state before consuming any rejected tokens. */
static void reconcile(struct context s, struct audit *a, const llama_token *t,
                      int start, int n, int kept, const float *rows) {
    if (kept < 1 || kept > n) abort();
    struct state cut = {0};
    if (a) {
        check_finite(rows, n);
        for (int i = 0; i < n; ++i) {
            const float *want = evaluate(a->shadow, 'S', t+i, start+i, 1, true);
            const float *got = rows+i*vocab;
            if (memcmp(got, want, stride)) {
                int j = 0;
                while (!memcmp(got+j, want+j, sizeof *got)) ++j;
                fprintf(stderr, "score %d: %a expected %a\n", j, got[j], want[j]);
                fail("score mismatch", start+i);
            }
            if (greedy_max(got, vocab) != scalar(want)) fail("argmax", start+i);
            ++a->rows;
            if (i+1 == kept && kept < n) cut = snapshot(a->shadow);
        }
        struct state full = snapshot(a->shadow);
        same_state(a, s, full, start+n);
        free(full.bytes);
    }
    if (kept == n) return;
    if (!llama_memory_seq_rm(s.mem, 0, start+kept, -1)) fail("rollback", start+kept);
    positions(s, start+kept);
    if (a) {
        same_state(a, s, cut, start+kept);
        llama_memory_clear(a->shadow.mem, true);
        if (llama_state_seq_set_data_ext(a->shadow.ctx, cut.bytes, cut.size, 0, flags) != cut.size)
            fail("restore", start+kept);
        ++a->restores;
        same_state(a, a->shadow, cut, start+kept);
        free(cut.bytes);
    }
}

struct request {
    uint32_t kind, mode, method, width, limit, audit, size, extra;
    char text[text_max+1];
    llama_token prompt[batch_max], guesses[batch_max];
};

static bool read_request(struct request *r) {
    uint32_t h[8];
    size_t count = fread(h, 1, sizeof h, stdin);
    if (!count && feof(stdin)) return false;
    if (count != sizeof h) exit(2);
    *r = (struct request){.kind=h[0], .mode=h[1], .method=h[2], .width=h[3], .limit=h[4],
                          .audit=h[5], .size=h[6], .extra=h[7]};
    if (r->kind > ids || !r->mode || r->mode > 127 ||
#ifdef AS_IF_DISPATCH
        !strchr("S02UVRW", r->mode) ||
#elif defined(AS_IF_TEAM)
        !strchr("S02UVR", r->mode) ||
#else
        !strchr("S02UV", r->mode) ||
#endif
        !r->method || r->method > 127 || !strchr("-NnLIAFB", r->method) ||
        r->width < 1 || r->width > batch_max || r->limit > batch_max || r->audit > 1 ||
        !r->size || r->size > (r->kind == ids ? batch_max : text_max) ||
#if defined(PLAIN) && defined(REJECTION_CONTROL)
        /* Diagnostic only: let the unhooked runtime verify a single
         * supplied proposal without enforcing serial equality. */
        r->audit || r->mode != '0' || r->method != 'F' || r->extra != r->width-1 ||
#else
        (r->method == 'F' ? !r->audit || r->extra != r->width-1 : r->extra != 0) ||
#endif
        (r->mode == 'S' && r->method != '-') ||
        (r->method == '-' && r->width != 1)) exit(2);
#if defined(PLAIN) && !defined(REJECTION_CONTROL)
    if ((r->mode != 'S' && r->mode != '0') || r->method != '-') exit(2);
#endif
    if (r->kind == ids) {
        read_bytes(r->prompt, r->size*sizeof(llama_token));
        for (unsigned i = 0; i < r->size; ++i) if ((unsigned)r->prompt[i] >= vocab) exit(2);
    } else {
        read_bytes(r->text, r->size);
        if (memchr(r->text, 0, r->size)) exit(2);
    }
    read_bytes(r->guesses, r->extra*sizeof(llama_token));
    for (unsigned i = 0; i < r->extra; ++i) if ((unsigned)r->guesses[i] >= vocab) exit(2);
    return true;
}

static int prompt(const struct request *r, llama_token *tokens) {
    if (r->kind == ids) {
        memcpy(tokens, r->prompt, r->size*sizeof *tokens);
        return r->size;
    }
    char formatted[text_max];
    int len = r->size;
    const char *text = r->text;
    if (r->kind == chat) {
        struct llama_chat_message msg = {"user", text};
        len = llama_chat_apply_template(template, &msg, 1, true, formatted, sizeof formatted);
        if (len <= 0 || (size_t)len > sizeof formatted) exit(2);
        text = formatted;
    }
    int n = llama_tokenize(dictionary, text, len, tokens, batch_max, true, r->kind == chat);
    if (n < 1 || n > batch_max) exit(2);
    return n;
}

static int propose(const struct request *r, llama_token *h, int used, int left, bool first) {
    int limit = (int)r->width < left ? (int)r->width - 1 : left - 1;
    if (r->method == 'F') {
        if (!first) return 0;
        memcpy(h+used, r->guesses, limit*sizeof *h);
        return limit;
    }
    if (terminal[h[used-1]] || !limit) return 0;
    switch (r->method) {
        case 'N': return simple_draft(h, used, limit, 12, 48);
        case 'n': return simple_draft(h, used, limit, 2, 5);
        case 'B':
            for (int i = 0; i < limit; ++i) h[used+i] = h[used-1];
            return limit;
        default: return greedy_draft(r->method, h, used, limit);
    }
}

struct round {
    int32_t n, kept;
    llama_token proposal[batch_max];
};

static void run(const struct request *r, struct context s, struct context shadow, float *out) {
    struct audit log = {.shadow=shadow};
    struct audit *a = r->audit ? &log : NULL;
    if (a) llama_memory_clear(shadow.mem, true);
    struct round rounds[batch_max];
    llama_token tokens[capacity];
    char decoded[text_max];
#ifdef AS_IF_TEAM
    struct sample before, after;
    pool_sample(&before);
    uint64_t wait0 = before.workers[0].wait;
#else
    uint64_t wait0 = runnable_wait(cpu);
#endif
    uint64_t start = ns();
    llama_memory_clear(s.mem, true);
    int prefix = prompt(r, tokens);
    if (r->mode == 'S') {
        for (int i = 0; i < prefix; ++i) {
            const float *row = evaluate(s, 'S', tokens+i, i, 1, true);
            if (a) reconcile(s, a, tokens+i, i, 1, 1, row);
            if (i+1 == prefix) memcpy(out, row, stride);
        }
    } else {
        const float *rows = evaluate(s, r->mode, tokens, 0, prefix, a != NULL);
        if (a) reconcile(s, a, tokens, 0, prefix, prefix, rows);
        memcpy(out, rows + (a ? (prefix-1)*vocab : 0), stride);
    }
    uint64_t ready = ns();
    int produced = 0, calls = 0, limit = r->limit;
    bool stopped = false;
    llama_token known = limit ? choose(out) : -1;
    while (produced < limit && !stopped) {
        int at = prefix + produced, left = limit - produced;
        tokens[at] = known;
        int n = 1;
        if (r->method != '-') n += propose(r, tokens, at+1, left, !calls);
        if (n < 1 || n > left || n > (int)r->width) abort();
        const float *rows = evaluate(s, r->mode, tokens+at, at, n, true);
        struct commitment b;
        if (r->method == '-') {
            bool halt = terminal[known];
            b = (struct commitment){1, halt || left == 1 ? -1 : choose(rows), halt};
        } else {
            b = greedy_accept(known, tokens+at, rows, n, left, vocab, terminal);
        }
        if (b.kept < 1 || b.kept > n) abort();
        memcpy(out + (produced+1)*vocab, rows, b.kept*stride);
        reconcile(s, a, tokens+at, at, n, b.kept, rows);
        rounds[calls].n = n;
        rounds[calls].kept = b.kept;
        memcpy(rounds[calls].proposal, tokens+at, n*sizeof *tokens);
        ++calls;
        produced += b.kept;
        stopped = b.stop;
        known = b.next;
    }
    uint64_t end = ns();
    int len = llama_detokenize(dictionary, tokens+prefix, produced, decoded, sizeof decoded, true, false);
    uint64_t finish = ns();
#ifdef AS_IF_TEAM
    pool_sample(&after);
    uint64_t wait1 = after.workers[0].wait;
#else
    uint64_t wait1 = runnable_wait(cpu);
#endif
    if (finish <= start || ready <= start || end < ready || wait1 < wait0 || len < 0 ||
        len > text_max || known != -1) abort();
    check_finite(out, produced+1);
    positions(s, prefix+produced);
    struct state kv = snapshot(s);
    uint64_t measures[] = {finish-start, end-ready, ready-start, wait1-wait0,
                           log.rows, log.bytes, log.compares, log.restores};
    uint32_t counts[] = {prefix, produced, calls, stopped, kv.size, len};
    emit(measures, sizeof measures);
    emit(counts, sizeof counts);
#ifdef AS_IF_TEAM
    pool_write(&before, &after);
#endif
    for (int i = 0; i < calls; ++i) {
        emit(&rounds[i].n, sizeof rounds[i].n);
        emit(&rounds[i].kept, sizeof rounds[i].kept);
        emit(rounds[i].proposal, rounds[i].n*sizeof *tokens);
    }
    emit(tokens, (prefix+produced)*sizeof *tokens);
    emit(out, (produced+1)*stride);
    emit(kv.bytes, kv.size);
    emit(decoded, len);
    if (fflush(stdout)) abort();
    free(kv.bytes);
}

#ifdef AS_IF_TEAM
#include "team_teacher.h"
#endif

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text")) {
        if (!strcmp(argv[2], "ggml_vec_dot_bf16")) return dump_ggml_dot();
#ifdef AS_IF_TEAM
        return dump_fixed_tile(argv[2]);
#elif !defined(PLAIN)
        int rc = dump_dot_tile(argv[2]);
        return rc == 2 ? dump_fixed_tile(argv[2]) : rc;
#else
        return 2;
#endif
    }
#ifdef AS_IF_TEAM
    bool teacher = argc == 5 && !strcmp(argv[4], "--teacher");
    if (argc != 4 && !teacher) return 2;
#else
    if (argc != 3) return 2;
#endif
    cpu = monitor_cpu(argv[2]);
    (void)runnable_wait(cpu);
    llama_log_set(quiet, NULL);
    llama_backend_init();
#ifdef AS_IF_TEAM
    workers = pool_open(cpu, argv[3]);
#endif
#ifndef PLAIN
    matrix_init();
#endif
    struct llama_model_params mp = llama_model_default_params();
    mp.n_gpu_layers = 0;
    struct llama_model *model = llama_model_load_from_file(argv[1], mp);
    if (!model) return 1;
    dictionary = llama_model_get_vocab(model);
    template = llama_model_chat_template(model, NULL);
    if (!dictionary || !template || llama_vocab_n_tokens(dictionary) != vocab ||
        llama_model_n_layer(model) != 30 || llama_model_n_embd(model) != 576) abort();
    for (int i = 0; i < vocab; ++i) terminal[i] = llama_vocab_is_eog(dictionary, i);
    struct context s = create(model), shadow = {0};
#ifdef AS_IF_TEAM
    pool_warm(s.ctx, s.batch);
    if (teacher) teacher_loop(s);
    else
#endif
    {
        float *out = malloc((batch_max+1)*stride);
        if (!out) abort();
        emit(terminal, sizeof terminal);
        if (fflush(stdout)) abort();
        struct request r;
        while (read_request(&r)) {
            if (r.audit && !shadow.ctx) shadow = create(model);
            run(&r, s, shadow, out);
        }
        free(out);
    }
    if (shadow.ctx) destroy(shadow);
    destroy(s);
#ifdef AS_IF_TEAM
    pool_close();
#endif
    llama_model_free(model);
    llama_backend_free();
}
