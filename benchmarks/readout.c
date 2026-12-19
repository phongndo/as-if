/* The same two IDs, position numbering, and fresh memory. Vary only
 * the requested positions. The diagnostic build can also choose the
 * reduction path of the final four products independently. */
#define _GNU_SOURCE
#include "llama.h"
#include "inference_wait.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ggml_text.h"

enum { width = 49152, state = 752+2*23052 };
static void quiet(enum ggml_log_level level, const char *s, void *data) {
    (void)data;
    if (level == GGML_LOG_LEVEL_ERROR) fputs(s, stderr);
}

static void emit(const void *p, size_t n) {
    if (fwrite(p, 1, n, stdout) != n) abort();
}

#ifdef INSPECT
#include <dlfcn.h>
#include <immintrin.h>
#include "ggml-cpu.h"
#include "ggml-cpu-impl.h"
#include "llamafile/sgemm.h"
#include "gguf.h"

enum { up, gate, down, logits, layers };
static const int kdim[] = {576, 576, 1536, 576};
static const int mdim[] = {1536, 1536, 576, width};
static const char *names[] = {
    "blk.29.ffn_up.weight", "blk.29.ffn_gate.weight", "blk.29.ffn_down.weight", "token_embd.weight"
};
static const unsigned char *weight[layers];
static uint64_t offset[layers];
static const char *norm_names[] = {"blk.29.ffn_norm.weight", "output_norm.weight"};
static float norm_weight[2][576], residual[2*576], correction[2*576], scaled[2][2*576];
static uint64_t norm_offset[2];
typedef void rms_fn(const struct ggml_compute_params *, struct ggml_tensor *, struct ggml_tensor *);
static rms_fn *rms;
static unsigned norms;
static unsigned seen, select_batch, call, log_first, copied;
static int outputs, activated;
typedef void swiglu_fn(int, float *, const float *, const float *);
static swiglu_fn *swiglu;
static float product[2][2*1536], activated_input[2*1536];
static int prompt;
static unsigned change;
enum { gate_swap=1, hidden_swap=2, final_swap=3 };

/* Each direction starts from its ordinary endpoint. Change just the
 * requested words at a single boundary in the last output position.
 * Index lists were found by comparing all BF16 inputs on a prior run. */
static const struct intervention {
    unsigned n;
    unsigned i[5], lo[5], hi[5];
} edit[2][4] = {
    {
        [gate_swap] = {1, {1326}, {0xc0af1db5}, {0xc0af1db6}},
        [hidden_swap] = {1, {1326}, {0xbd96}, {0xbd95}},
        [final_swap] = {5, {109,192,241,289,507}, {0xbc33,0xbae3,0xbbc0,0x3e4b,0x4066},
                                                   {0xbc34,0xbae2,0xbbbf,0x3e4c,0x4065}},
    }, {
        [gate_swap] = {2, {205,948}, {0x36960000,0x3a094e00}, {0x36930000,0x3a094800}},
        [hidden_swap] = {2, {205,948}, {0x36c6,0x39f6}, {0x36c2,0x39f5}},
        [final_swap] = {1, {377}, {0xbfbe}, {0xbfbf}},
    }
};
static unsigned changed;

static void packed(const float *x, const void *y, int n) {
    for (int j = 0; j < n; ++j) {
        uint32_t w;
        memcpy(&w, x+j, 4);
        uint16_t u = (w+0x7fffu+((w>>16)&1))>>16;
        if (!isfinite(x[j]) || memcmp((const char *)y+2*j, &u, 2)) abort();
    }
}

static void f32_shape(const struct ggml_tensor *x, int n) {
    if (!x || x->type != GGML_TYPE_F32 || x->ne[0] != 576 || x->ne[1] != n ||
        x->ne[2] != 1 || x->ne[3] != 1 || x->nb[0] != 4 || x->nb[1] != 4*576 ||
        !x->data) abort();
}

/* Two fused RMSNorm nodes surround the last FFN. Snapshot before
 * execution in case the library reuses the input storage. */
void ggml_compute_forward_rms_norm_mul_fused(const struct ggml_compute_params *p,
                                            struct ggml_tensor *node, struct ggml_tensor *dst) {
    unsigned index = norms++;
    if (p->nth != 1 || p->ith || index > 60 || !node || !dst) abort();
    if (index < 59) {
        rms(p, node, dst);
        return;
    }
    int final = index == 60;
    if (call != (final ? 210u : 207u) || seen != (final ? 7u : 0u) ||
        (dst->src[0] == node) == (dst->src[1] == node)) abort();
    const struct ggml_tensor *w = dst->src[dst->src[0] == node];
    f32_shape(node->src[0], outputs);
    f32_shape(dst, outputs);
    f32_shape(w, 1);
    if (memcmp(w->data, norm_weight[final], sizeof norm_weight[final])) abort();
    float x[2*576], eps;
    int n = 576*outputs;
    memcpy(&eps, node->op_params, 4);
    if (!isfinite(eps) || eps <= 0) abort();
    memcpy(x, node->src[0]->data, 4*n);
    if (final) {
        for (int j = 0; j < n; ++j) {
            float plus = correction[j] + residual[j];
            if (memcmp(x+j, &plus, 4)) abort();
        }
    } else {
        memcpy(residual, x, 4*n);
    }
    rms(p, node, dst);
    memcpy(scaled[final], dst->data, 4*n);
    emit(&eps, 4);
    emit(x, 4*n);
    emit(scaled[final], 4*n);
}

static void exchange(unsigned where, void *v, size_t bytes) {
    if (change >> 8 != where) return;
    const struct intervention *e = &edit[prompt][where];
    unsigned mask = change & 255;
    if (!mask || mask >= 1u << e->n || (select_batch && select_batch != 15) || outputs != 2 ||
        ++changed != 1) abort();
    for (unsigned i = 0; i < e->n; ++i) if ((mask>>i)&1) {
        unsigned char *p = (unsigned char *)v + bytes*e->i[i];
        unsigned from = select_batch ? e->hi[i] : e->lo[i];
        unsigned to = select_batch ? e->lo[i] : e->hi[i];
        if (memcmp(p, &from, bytes)) abort();
        memcpy(p, &to, bytes);
    }
}

void ggml_vec_swiglu_f32(int n, float *y, const float *x, const float *g) {
    if (n != 1536) abort();
    if (!seen) {
        swiglu(n, y, x, g);
        return;
    }
    if (seen != 3 || activated >= outputs ||
        memcmp(x, product[gate]+n*activated, 4*n) || memcmp(g, product[up]+n*activated, 4*n)) abort();
    float arg[1536];
    memcpy(arg, x, sizeof arg);
    if (activated == 1) exchange(gate_swap, arg, 4);
    swiglu(n, y, arg, g);
    memcpy(activated_input+n*activated, y, 4*n);
    ++activated;
}
static struct {
    int m, k;
    const void *a;
    unsigned char b[4*1536], c[8*1536];
} before[207];
static __typeof__(llamafile_sgemm) *original;
typedef void dot(int, float *, size_t, ggml_bf16_t *, size_t, ggml_bf16_t *, size_t, int);
static dot *row;

static void load(const char *file) {
    original = dlsym(RTLD_NEXT, "llamafile_sgemm");
    row = dlsym(RTLD_NEXT, "ggml_vec_dot_bf16");
    swiglu = dlsym(RTLD_NEXT, "ggml_vec_swiglu_f32");
    rms = dlsym(RTLD_NEXT, "ggml_compute_forward_rms_norm_mul_fused");
    if (!original || original == llamafile_sgemm || !row ||
        !swiglu || swiglu == ggml_vec_swiglu_f32 ||
        !rms || rms == ggml_compute_forward_rms_norm_mul_fused ||
        (ggml_vec_dot_t)row != ggml_get_type_traits_cpu(GGML_TYPE_BF16)->vec_dot) abort();
    struct gguf_context *meta = gguf_init_from_file(file, (struct gguf_init_params){.no_alloc=true});
    FILE *f = fopen(file, "rb");
    if (!meta || !f) abort();
    for (int l = 0; l < layers; ++l) {
        int64_t i = gguf_find_tensor(meta, names[l]);
        size_t bytes = 2u*kdim[l]*mdim[l];
        unsigned char *a = malloc(bytes);
        if (i < 0 || !a || gguf_get_tensor_type(meta, i) != GGML_TYPE_BF16 ||
            gguf_get_tensor_size(meta, i) != bytes || gguf_get_tensor_ne(meta, i)[0] != kdim[l] ||
            gguf_get_tensor_ne(meta, i)[1] != mdim[l]) abort();
        offset[l] = gguf_get_data_offset(meta) + gguf_get_tensor_offset(meta, i);
        if (fseeko(f, offset[l], SEEK_SET) || fread(a, 1, bytes, f) != bytes) abort();
        weight[l] = a;
    }
    for (int l = 0; l < 2; ++l) {
        int64_t i = gguf_find_tensor(meta, norm_names[l]);
        size_t bytes = sizeof norm_weight[l];
        if (i < 0 || gguf_get_tensor_type(meta, i) != GGML_TYPE_F32 ||
            gguf_get_tensor_size(meta, i) != bytes || gguf_get_tensor_ne(meta, i)[0] != 576) abort();
        norm_offset[l] = gguf_get_data_offset(meta) + gguf_get_tensor_offset(meta, i);
        if (fseeko(f, norm_offset[l], SEEK_SET) || fread(norm_weight[l], 1, bytes, f) != bytes) abort();
    }
    gguf_free(meta);
    if (fclose(f)) abort();
    emit(offset, sizeof offset);
    emit(norm_offset, sizeof norm_offset);
}

/* Repeat the hardware dots. Force scalar horizontal additions to make
 * their order independent of the code in either library implementation. */
static float oracle(const unsigned char *a, const unsigned char *b, int k, int batch) {
    double sum = 0;
    for (int t = 0; t < (batch ? 1 : 2); ++t) {
        __m512 z = _mm512_setzero_ps();
        for (int i = 64*t; i < 2*k; i += batch ? 64 : 128) {
            __m512i x = _mm512_loadu_si512(a+i), y = _mm512_loadu_si512(b+i);
            __asm__ volatile ("vdpbf16ps %2,%1,%0" : "+v"(z) : "v"(x), "v"(y));
        }
        float r[16];
        _mm512_storeu_ps(r, z);
        for (int d = 8; d; d /= 2) for (int j = 0; j < d; ++j)
            __asm__ volatile ("addss %1,%0" : "+x"(r[j]) : "x"(r[j+d]));
        if (batch) return r[0];
        double reduced = r[0];
        __asm__ volatile ("addsd %1,%0" : "+x"(sum) : "x"(reduced));
    }
    return (float)sum;
}

bool llamafile_sgemm(const struct ggml_compute_params *p, int64_t m, int64_t n, int64_t k,
                     const void *a, int64_t lda, const void *b, int64_t ldb,
                     void *c, int64_t ldc, int ta, int tb, int tc) {
    if (ta != GGML_TYPE_BF16 || tb != GGML_TYPE_BF16 || tc != GGML_TYPE_F32)
        return original(p, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
    if (p->nth != 1 || p->ith || p->use_ref || (_mm_getcsr() & 0xffc0u) != 0x1f80u ||
        lda != k || ldb != k || ldc != m || call >= 211) abort();
    unsigned index = call++;
    if (index < 207) {
        if (n != 2 || m < 1 || m > 1536 || k < 1 || k > 1536 ||
            !original(p, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc)) abort();
        if (log_first) {
            before[index].m = m;
            before[index].k = k;
            before[index].a = a;
            memcpy(before[index].b, b, 4*k);
            memcpy(before[index].c, c, 8*m);
        } else if (before[index].m != m || before[index].k != k || before[index].a != a ||
                   memcmp(before[index].b, b, 4*k) || memcmp(before[index].c, c, 8*m)) abort();
        return true;
    }
    int l = 0;
    while (l < layers && (m != mdim[l] || k != kdim[l] || memcmp(a, weight[l], 2*m*k))) ++l;
    if (l == layers || n != outputs || (seen & (1u<<l))) abort();
    ggml_bf16_t replaced[2*1536];
    if (l == down) {
        if (seen != 3 || activated != outputs) abort();
        emit(activated_input, 4*k*n);
        packed(activated_input, b, k*n);
    } else {
        if (norms != (l == logits ? 61u : 60u)) abort();
        packed(scaled[l == logits], b, k*n);
    }
    if (l == logits && seen != 7) abort();
    if (n == 2 && (l == down || l == logits)) {
        memcpy(replaced, b, 4*k);
        exchange(l == down ? hidden_swap : final_swap, replaced+k, 2);
        b = replaced;
    }
    seen |= 1u<<l;
    int batch = (select_batch>>l)&1;
    if (batch) {
        if (n != 2 || !original(p, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc)) abort();
    } else {
        /* Explicit row calls give access to C before its first consumer. */
        for (int j = 0; j < n; ++j) for (int i = 0; i < m; ++i)
            row(k, (float *)c + j*m+i, 0, (ggml_bf16_t *)a + i*k, 0,
                (ggml_bf16_t *)b + j*k, 0, 1);
    }
    for (int j = 0; j < n; ++j) for (int i = 0; i < m; ++i) {
        float r = oracle(weight[l]+2*i*k, (const unsigned char *)b+2*j*k, k, batch);
        if (!isfinite(r) || memcmp((float *)c+j*m+i, &r, sizeof r)) abort();
        ++copied;
    }
    uint32_t id = l;
    if (l == gate || l == up) memcpy(product[l], c, 4*m*n);
    if (l == down) memcpy(correction, c, 4*m*n);
    emit(&id, sizeof id);
    emit(b, 2*k*n);
    emit(c, 4*m*n);
    return true;
}
#endif

static void run(struct llama_context *ctx, struct llama_batch_ext *b, const llama_token ids[2],
                unsigned mask, unsigned policy, int first, unsigned swap) {
    int n = mask == 3 ? 2 : 1;
    uint32_t h[] = {ids[0], ids[1], mask, policy, swap};
    emit(h, sizeof h);
    llama_memory_t mem = llama_get_memory(ctx);
    llama_memory_clear(mem, true);
    llama_batch_ext_clear(b);
    for (int i = 0; i < 2; ++i) {
        llama_pos pos = i;
        if (llama_batch_ext_add_token(b, 0, ids[i]) != i || !llama_batch_ext_set_pos(b, i, &pos) ||
            !llama_batch_ext_set_output_logits(b, i, (mask>>i)&1)) abort();
    }
#ifdef INSPECT
    seen = call = copied = norms = 0;
    activated = changed = 0;
    change = swap;
    select_batch = policy;
    outputs = n;
    log_first = first;
#else
    (void)first;
#endif
    if (llama_process(ctx, LLAMA_PROCESS_TYPE_DECODE, b)) abort();
    llama_synchronize(ctx);
#ifdef INSPECT
    if (call != 211 || seen != 15 || copied != 52800u*n || changed != !!swap || norms != 61) abort();
#endif
    const float *scores = llama_get_logits(ctx);
    if (!scores || llama_memory_seq_pos_min(mem, 0) != 0 ||
        llama_memory_seq_pos_max(mem, 0) != 1) abort();
    for (int i = 0; i < n*width; ++i) if (!isfinite(scores[i])) abort();
    for (int i = 0, j = 0; i < 2; ++i) if ((mask>>i)&1)
        if (llama_get_logits_ith(ctx, i) != scores + width*j++) abort();
    emit(scores, 4*n*width);
    uint8_t kv[state];
    if (llama_state_seq_get_size(ctx, 0) != sizeof kv ||
        llama_state_seq_get_data(ctx, kv, sizeof kv, 0) != sizeof kv) abort();
    emit(kv, sizeof kv);
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "ggml_vec_dot_bf16"))
        return dump_ggml_dot();
    if (argc != 3) return 2;
    int cpu = monitor_cpu(argv[2]);
    (void)runnable_wait(cpu);
    llama_log_set(quiet, NULL);
    llama_backend_init();
    struct llama_model_params mp = llama_model_default_params();
    mp.n_gpu_layers = 0;
    struct llama_model *model = llama_model_load_from_file(argv[1], mp);
    if (!model || llama_vocab_n_tokens(llama_model_get_vocab(model)) != width ||
        llama_model_n_layer(model) != 30 || llama_model_n_embd(model) != 576) abort();
#ifdef INSPECT
    load(argv[1]);
#endif
    const char *text[] = {"[xd", ".\"l"};
    for (int t = 0; t < 2; ++t) {
        llama_token ids[2];
        if (llama_tokenize(llama_model_get_vocab(model), text[t], 3, ids, 2, true, false) != 2) abort();
        for (int pass = 0; pass < 2; ++pass) {
            struct llama_context_params cp = llama_context_default_params();
            cp.n_threads = cp.n_threads_batch = 1;
            cp.n_ctx = 256;
            cp.n_batch = cp.n_ubatch = 128;
            cp.no_perf = true;
            struct llama_context *ctx = llama_init_from_model(model, cp);
            if (!ctx || llama_n_ctx(ctx) != 256 || llama_n_seq_max(ctx) != 1) abort();
            struct llama_batch_ext *b = llama_batch_ext_init(ctx);
            if (!b) abort();
            run(ctx, b, ids, pass ? 3 : 2, pass ? 15 : 0, 1, 0);
            run(ctx, b, ids, pass ? 2 : 3, pass ? 0 : 15, 0, 0);
            run(ctx, b, ids, 1, 0, 0, 0);
#ifdef INSPECT
            prompt = t;
            if (!pass) for (unsigned j = 0; j < 15; ++j) run(ctx, b, ids, 3, j, 0, 0);
            if (pass) for (unsigned j = 1; j <= 3; ++j)
                for (unsigned i = 1; i < (1u<<edit[t][j].n); ++i)
                    for (unsigned mode = 0; mode <= 15; mode += 15)
                        run(ctx, b, ids, 3, mode, 0, (j<<8)|i);
#endif
            llama_batch_ext_free(b);
            llama_free(ctx);
            (void)runnable_wait(cpu);
        }
    }
#ifdef INSPECT
    for (int l = 0; l < layers; ++l) free((void *)weight[l]);
#endif
    llama_model_free(model);
    llama_backend_free();
    return fflush(stdout) != 0;
}
