/* One process, one model and one CPU worker. Harness for an unmodified,
 * separately built libllama. Separate experiments interpose the CPU
 * converter or the matrix dispatch. The stock build overrides neither. */
#define _GNU_SOURCE
#include "clock.h"
#include "llama.h"
#include "ggml-cpu.h"
#include "../tests/kernels/vectors.h"
#include "../tests/kernels/live.h"
#include <dlfcn.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

#ifdef MATRIX
#include "matrix.h"
#include "../tests/kernels/dot_text.h"
#include "../tests/kernels/fixed_text.h"
#include "../tests/kernels/ggml_text.h"
#ifdef TIMING
#include "inference_wait.h"
#endif
#endif

typedef void convert(const float *, ggml_bf16_t *, int64_t);

#ifndef STOCK
/* Assembly uses the same System V ABI; n is nonnegative. */
extern convert candidate __asm__(CONVERTER);
static convert *original, *active;

#ifdef TRACE
struct stats {
    uint64_t calls, elements, zeros, tiny, changed, nonfinite;
    int64_t min, max;
};
static struct stats counts;
static uint64_t public_calls, ref_calls;
static convert *public_row, *ref_row;

void ggml_fp32_to_bf16_row(const float *x, ggml_bf16_t *y, int64_t n) {
    ++public_calls;
    public_row(x, y, n);
}

void ggml_fp32_to_bf16_row_ref(const float *x, ggml_bf16_t *y, int64_t n) {
    ++ref_calls;
    ref_row(x, y, n);
}

static void trace_row(const float *x, const ggml_bf16_t *y, int64_t n) {
    if (n < 0) abort();
    if (!counts.calls || n < counts.min) counts.min = n;
    if (n > counts.max) counts.max = n;
    ++counts.calls;
    counts.elements += (uint64_t)n;
    for (int64_t i = 0; i < n; ++i) {
        uint32_t v;
        memcpy(&v, x + i, sizeof v);
        uint32_t mag = v & 0x7fffffff;
        counts.zeros += mag == 0;
        counts.tiny += mag > 0 && mag < 0x800000;
        counts.changed += mag > 0x8000 && mag < 0x800000;
        counts.nonfinite += mag >= 0x7f800000;
        if (y[i].bits != expected_bf16(v)) {
            fprintf(stderr, "BF16 row mismatch n=%" PRId64 " i=%" PRId64 " x=%08x\n", n, i, v);
            abort();
        }
    }
}

static void report(const char *phase) {
    fprintf(stderr, "%s %s public=%" PRIu64 " ref=%" PRIu64 " cpu=%" PRIu64
            " elements=%" PRIu64 " n=%" PRId64 "..%" PRId64 " zeros=%" PRIu64
            " subnormals=%" PRIu64 " would_flush=%" PRIu64 " nonfinite=%" PRIu64 "\n",
            active == original ? "stock" : CONVERTER, phase, public_calls, ref_calls,
            counts.calls, counts.elements, counts.min, counts.max, counts.zeros, counts.tiny,
            counts.changed, counts.nonfinite);
    if (strcmp(phase, "init") && !counts.calls) abort();
    counts = (struct stats){0};
    public_calls = ref_calls = 0;
}
#endif

/* The dynamic relocation in ggml's CPU type table must resolve here.
 * Both timed arms have this same extra indirect call. */
void ggml_cpu_fp32_to_bf16(const float *x, ggml_bf16_t *y, int64_t n) {
    active(x, y, n);
#ifdef TRACE
    trace_row(x, y, n);
#endif
}

static convert *lookup(const char *name) {
    convert *fn = (convert *)dlsym(RTLD_NEXT, name);
    if (!fn) { fprintf(stderr, "%s: %s\n", name, dlerror()); exit(1); }
    return fn;
}
#endif

static void quiet(enum ggml_log_level level, const char *s, void *opaque) {
    (void)opaque;
    if (level == GGML_LOG_LEVEL_ERROR) fputs(s, stderr);
}

static void emit(const void *address, size_t count) {
    if (fwrite(address, 1, count, stdout) != count) abort();
}

enum { max_batch = 128, max_steps = 16 };
#ifdef ALL_LOGITS
enum { all_logits = 1 };
#else
enum { all_logits = 0 };
#endif

static struct llama_batch_ext *batch(struct llama_context *ctx, llama_token *tokens,
                                     int start, int count) {
    struct llama_batch_ext *b = llama_batch_ext_init(ctx);
    if (!b) abort();
    for (int i = 0; i < count; ++i) {
        llama_pos pos = start + i;
        int idx = llama_batch_ext_add_token(b, 0, tokens[pos]);
        if (idx < 0 || !llama_batch_ext_set_pos(b, idx, &pos) ||
            !llama_batch_ext_set_output_logits(b, idx, all_logits || i+1 == count)) abort();
    }
    return b;
}

int main(int argc, char **argv) {
#ifdef MATRIX
    if (argc == 3 && !strcmp(argv[1], "--text")) {
        if (!strcmp(argv[2], "ggml_vec_dot_bf16")) return dump_ggml_dot();
        int rc = dump_dot_tile(argv[2]);
        return rc == 2 ? dump_fixed_tile(argv[2]) : rc;
    }
#endif
#ifdef ROW_TEXT
    extern const unsigned char as_if_bf16_row_end[];
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], CONVERTER))
        return dump_live_text((uintptr_t)candidate, (uintptr_t)as_if_bf16_row_end);
#endif
#if defined(MATRIX) && defined(TIMING)
    /* The extra argument opts into the extended timing protocol. Keep
     * the original wire format for existing inference experiments. */
    if (argc != 5 && argc != 6) return 2;
    const int cpu = argc == 6 ? monitor_cpu(argv[5]) : -1;
    if (cpu >= 0) (void)runnable_wait(cpu);
#else
    if (argc != 5) return 2;
#endif
    const int prompt = atoi(argv[2]), steps = atoi(argv[3]), seed = atoi(argv[4]);
    if (prompt < 1 || prompt > max_batch || steps < 0 || steps > max_steps || seed < 0) return 2;
#ifndef STOCK
    original = active = lookup("ggml_cpu_fp32_to_bf16");
    if (original == ggml_cpu_fp32_to_bf16) abort();
#ifdef TRACE
    public_row = lookup("ggml_fp32_to_bf16_row");
    ref_row = lookup("ggml_fp32_to_bf16_row_ref");
#endif
#endif
    llama_log_set(quiet, NULL);
    llama_backend_init();
#ifdef MATRIX
    matrix_init();
#endif
    if (ggml_get_type_traits_cpu(GGML_TYPE_BF16)->from_float !=
        (ggml_from_float_t)ggml_cpu_fp32_to_bf16) {
        fputs("unexpected CPU converter binding\n", stderr);
        return 1;
    }
    struct llama_model_params mp = llama_model_default_params();
    mp.n_gpu_layers = 0;
    struct llama_model *model = llama_model_load_from_file(argv[1], mp);
    if (!model) return 1;
    struct llama_context_params cp = llama_context_default_params();
    cp.n_threads = cp.n_threads_batch = 1;
    cp.n_ctx = 256;
    cp.n_batch = cp.n_ubatch = max_batch;
    cp.no_perf = true;
    struct llama_context *ctx = llama_init_from_model(model, cp);
    if (!ctx) return 1;
    const struct llama_vocab *vocab = llama_model_get_vocab(model);
    int width = llama_vocab_n_tokens(vocab);
    if (width <= 0 || width > 1000000) abort();
    const char *const sentences[] = {
        " Looking southwest across the lake, we saw two boats heading for shore.",
        " A binary fraction can have a very long decimal expansion.",
        " The first train leaves at seven, with a connection at noon.",
    };
    char text[8192] = {0};
    uint32_t rng = (unsigned)seed;
    for (int i = 0; i < 32; ++i) {
        rng = rng * 1664525u + 1013904223u;
        strcat(text, sentences[(rng >> 16) % 3]);
    }
    llama_token tokens[2048];
    if (llama_tokenize(vocab, text, (int)strlen(text), tokens, 2048, true, false) <
        prompt + steps) abort();
    struct llama_batch_ext *batches[1 + max_steps];
    batches[0] = batch(ctx, tokens, 0, prompt);
    for (int i = 1; i <= steps; ++i) batches[i] = batch(ctx, tokens, prompt+i-1, 1);
    struct llama_batch_ext *serial[max_batch];
    if (all_logits)
        for (int i = 0; i < prompt; ++i) serial[i] = batch(ctx, tokens, i, 1);
    size_t bytes = (size_t)width * sizeof(float);
    int outputs = all_logits ? prompt : 1;
    float *out = malloc(bytes * (steps+outputs));
    if (!out) abort();
    emit(&width, sizeof width);
    emit(tokens, (prompt+steps)*sizeof *tokens);
    fflush(stdout);
#ifdef TRACE
    fprintf(stderr, "seed=%d prompt=%d decode=%d vocab=%d layers=%d\n",
            seed, prompt, steps, width, llama_model_n_layer(model));
    report("init");
#endif
    int mode;
    while ((mode = getchar()) != EOF) {
        int sequential = all_logits && mode == 'S';
        if (sequential) mode = '0';
#ifdef MATRIX
        matrix_select(mode);
#else
        if (mode != '0' && mode != '1') abort();
#ifdef STOCK
        if (mode != '0') abort();
#else
        active = mode == '0' ? original : candidate;
#endif
#endif
        llama_memory_clear(llama_get_memory(ctx), true);
#ifdef TIMING
#ifdef MATRIX
        uint64_t before = cpu < 0 ? 0 : runnable_wait(cpu);
#endif
        uint64_t start = ns();
#endif
        int prefill = sequential ? prompt : 1;
        for (int i = 0; i < steps+prefill; ++i) {
            struct llama_batch_ext *b = sequential && i < prompt ? serial[i] : batches[i+1-prefill];
            if (llama_process(ctx, LLAMA_PROCESS_TYPE_DECODE, b)) abort();
            llama_synchronize(ctx);
            size_t pos = sequential || !i ? i : i+outputs-1;
            memcpy(out + pos * width, llama_get_logits(ctx), bytes * (sequential || i ? 1 : outputs));
#ifdef TRACE
            if (!i) report("prefill");
#endif
#ifdef MATRIX_TRACE
            if (i+1 == prefill)
                matrix_report(sequential ? "serial" : "prefill", sequential ? 1 : prompt,
                              prefill, all_logits);
#endif
        }
#ifdef TIMING
        uint64_t end = ns();
        if (end <= start) abort();
        uint64_t elapsed = end - start;
#ifdef MATRIX
        uint64_t after = cpu < 0 ? 0 : runnable_wait(cpu);
        if (after < before) abort();
        uint64_t waiting = after - before;
#endif
#else
        uint64_t elapsed = 0;
#endif
#ifdef TRACE
        if (steps) report("decode");
#endif
#ifdef MATRIX_TRACE
        if (steps) matrix_report("decode", 1, steps, all_logits);
#endif
#ifdef MATRIX
        matrix_verify(prompt, steps, all_logits, sequential);
#endif
        for (size_t i = 0; i < (size_t)width * (steps+outputs); ++i)
            if (!isfinite(out[i])) abort();
        emit(&elapsed, sizeof elapsed);
#if defined(MATRIX) && defined(TIMING)
        if (cpu >= 0) emit(&waiting, sizeof waiting);
#endif
        emit(out, bytes * (steps + outputs));
        fflush(stdout);
    }
    free(out);
    for (int i = 0; i <= steps; ++i) llama_batch_ext_free(batches[i]);
    if (all_logits)
        for (int i = 0; i < prompt; ++i) llama_batch_ext_free(serial[i]);
    llama_free(ctx);
    llama_model_free(model);
    llama_backend_free();
}
