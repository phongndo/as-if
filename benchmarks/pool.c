/* The pinned CPU library calls llamafile_sgemm once per worker after
 * converting the input and entering a team barrier. The next graph
 * node also follows a barrier. Keep all counters private between them. */
#define _GNU_SOURCE
#include "pool.h"
#include "matrix.h"
#include "../experiments/matrix/team.h"
#include "ggml-cpu.h"
#include "ggml-cpu-impl.h"
#include "llamafile/sgemm.h"
#include <dlfcn.h>
#include <inttypes.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <xmmintrin.h>

typedef void dot(int, float *, size_t, ggml_bf16_t *, size_t, ggml_bf16_t *, size_t, int);
typedef void attention(const struct ggml_compute_params *, struct ggml_tensor *);
extern attention ggml_compute_forward_flash_attn_ext;
static attention *original_attention;
static __typeof__(llamafile_sgemm) *sgemm;
static dot *row;
static ggml_threadpool_t pool;
static int count, mode;
static _Thread_local pid_t identity;

struct worker {
    _Alignas(128) pid_t tid;
    int cpu;
    uint32_t frequency[5][2];
    uint32_t attention, vector, long_queries, ready, rows, batch, wide;
    uint64_t outputs;
};
static struct worker worker[max_team];

void matrix_init(void) {
    original_attention = dlsym(RTLD_NEXT, "ggml_compute_forward_flash_attn_ext");
    sgemm = dlsym(RTLD_NEXT, "llamafile_sgemm");
    row = dlsym(RTLD_NEXT, "ggml_vec_dot_bf16");
    if (!original_attention || original_attention == ggml_compute_forward_flash_attn_ext ||
        !sgemm || sgemm == llamafile_sgemm || !row ||
        (ggml_vec_dot_t)row != ggml_get_type_traits_cpu(GGML_TYPE_BF16)->vec_dot) abort();
}

int pool_open(int main, const char *size) {
    char *end;
    long n = strtol(size, &end, 10);
    if (size == end || *end || n <= 0 || n > max_team || main >= CPU_SETSIZE ||
        main >= GGML_MAX_N_THREADS || main < n-1) exit(2);
    count = n;
    struct ggml_threadpool_params tp = ggml_threadpool_params_default(count);
    tp.strict_cpu = true;
    tp.poll = 0;
    for (int j = 0; j < count; ++j) {
        int c = j ? main-count+j : main;
        worker[j].cpu = c;
        tp.cpumask[c] = true;
    }
    pool = ggml_threadpool_new(&tp);
    /* ggml_threadpool_get_n_threads is declared but not exported in this
     * build. Check nth, all the worker identities and CPUs on a warm graph. */
    if (!pool) abort();
    return count;
}

void pool_attach(struct llama_context *ctx) {
    llama_attach_threadpool(ctx, pool, pool);
}

void pool_close(void) {
    ggml_threadpool_free(pool);
}

static void pin(struct worker *w) {
    cpu_set_t mask;
    if (w->tid <= 0 || sched_getaffinity(w->tid, sizeof mask, &mask) ||
        CPU_COUNT(&mask) != 1 || !CPU_ISSET(w->cpu, &mask)) {
        fprintf(stderr, "expected TID %d on CPU %d\n", w->tid, w->cpu);
        abort();
    }
}

void pool_sample(struct sample *s) {
    if (gettid() != worker[0].tid || (_mm_getcsr() & 0xffc0u) != 0x1f80u) abort();
    for (int i = 0; i < count; ++i) {
        pin(worker+i);
        char path[80];
        int n = snprintf(path, sizeof path, "/proc/self/task/%d/schedstat", worker[i].tid);
        if (n <= 0 || n >= (int)sizeof path) abort();
        FILE *f = fopen(path, "r");
        struct cpu_use *w = &s->workers[i];
        if (!f || fscanf(f, "%" SCNu64 " %" SCNu64, &w->run, &w->wait) != 2 || fclose(f)) abort();
    }
}

void pool_write(const struct sample *before, const struct sample *after) {
    for (int i = 0; i < count; ++i) {
        struct cpu_use a = before->workers[i], b = after->workers[i];
        if (b.run < a.run || b.wait < a.wait) abort();
        uint64_t fields[] = {worker[i].tid, worker[i].cpu, b.run-a.run, b.wait-a.wait};
        if (fwrite(fields, sizeof fields, 1, stdout) != 1) abort();
    }
}

static struct worker *here(const struct ggml_compute_params *p) {
    if (!pool || pool != p->threadpool || p->nth != count || p->ith < 0 || p->ith >= count ||
        p->use_ref || (_mm_getcsr() & 0xffc0u) != 0x1f80u) abort();
    struct worker *w = worker+p->ith;
    if (!identity) {
        if (w->tid) abort();
        identity = w->tid = gettid();
        pin(w);
    }
    if (identity != w->tid) abort();
    return w;
}

static void original_row(int k, float *c, const void *a, const void *b) {
    row(k, c, 0, (ggml_bf16_t *)a, 0, (ggml_bf16_t *)b, 0, 1);
}

/* Per-query rows and widths for the pinned 30-layer SmolLM2. */
static const struct { int m, k; unsigned total, final; } shape[] = {
    {576,576,60,0}, {192,576,60,0}, {1536,576,60,2}, {576,1536,30,1}, {49152,576,1,1},
};

bool llamafile_sgemm(const struct ggml_compute_params *p, int64_t m, int64_t n, int64_t k,
                     const void *a, int64_t lda, const void *b, int64_t ldb,
                     void *c, int64_t ldc, int ta, int tb, int tc) {
    if (ta != GGML_TYPE_BF16 || tb != GGML_TYPE_BF16 || tc != GGML_TYPE_F32)
        return sgemm(p, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
    struct worker *w = here(p);
    unsigned j = 0;
    while (j < 5 && (m != shape[j].m || k != shape[j].k)) ++j;
    if (j == 5 || lda != k || ldb != k || ldc != m || n < 1 || n > 128) abort();
    if (n != 1) {
        if (w->wide && w->wide != n) abort();
        w->wide = n;
    }
    ++w->frequency[j][n != 1];
    if (mode == '0' || mode == '2') {
        bool taken = mode == '0' && sgemm(p, m, n, k, a, lda, b, ldb, c, ldc, ta, tb, tc);
        if (taken) ++w->batch;
        else ++w->rows;
        if (taken != (n > 1 && mode == '0')) abort();
        return taken;
    }
#ifdef AS_IF_DISPATCH
    if (mode == 'W' && n == 1) {
        ++w->rows;
        return false;
    }
#endif
    enum implementation impl =
        (mode == 'U'
#ifdef AS_IF_DISPATCH
         || mode == 'W'
#endif
        ) ? ASSEMBLY : mode == 'V' ? COMPILER : LINKED;
    struct portion z;
    if (!team_product(impl, original_row, p->ith, count, m, n, k, a, lda, b, ldb, c, ldc, &z)
        || z.retries) abort();
    const int r = n == 1 ? 8 : 4;
    if (z.first != m*p->ith/(count*r)*r || z.end != m*(p->ith+1)/(count*r)*r) abort();
    ++w->ready;
    w->outputs += (z.end-z.first)*n;
    return true;
}

void ggml_compute_forward_flash_attn_ext(const struct ggml_compute_params *p,
                                         struct ggml_tensor *dst) {
    struct worker *w = here(p);
    struct ggml_compute_params q = *p;
    q.use_ref = mode != '0';
    if (dst->src[1]->ne[1] >= 512) abort();
    ++w->attention;
    w->vector += q.use_ref;
    w->long_queries += dst->src[0]->ne[1] >= 64;
    original_attention(&q, dst);
}

void matrix_select(int command) {
#ifdef AS_IF_DISPATCH
    if (!command || !strchr("02UVRW", command)) abort();
#else
    if (!command || !strchr("02UVR", command)) abort();
#endif
    mode = command;
    for (int i = 0; i < count; ++i) {
        struct worker *w = worker+i;
        *w = (struct worker){.cpu=w->cpu, .tid=w->tid};
    }
}

void matrix_verify(int prompt, int steps, int all, int sequential) {
    if (steps || sequential || prompt <= 0 || prompt > 128) abort();
#ifdef AS_IF_DISPATCH
    bool hybrid = mode == 'W';
#else
    bool hybrid = false;
#endif
    bool custom = mode != '0' && mode != '2';
    unsigned expect_rows = hybrid ? (prompt == 1 ? 211u : (all ? 0u : 4u)) : 0u;
    unsigned expect_ready = hybrid ? (211u - expect_rows) : (custom ? 211u : 0u);
    uint64_t outputs = 0;
    for (int i = 0; i < count; ++i) {
        const struct worker *w = worker+i;
        if (w->tid <= 0 || w->wide != (prompt == 1 ? 0u : (unsigned)prompt) ||
            w->attention != 30 || w->vector != (mode == '0' ? 0u : 30u) ||
            w->long_queries != (prompt >= 64 ? 30u : 0u) || w->ready != expect_ready ||
            (hybrid && w->rows != expect_rows) ||
            w->ready+w->rows+w->batch != 211u) abort();
        for (unsigned j = 0; j < 5; ++j) {
            unsigned last = prompt == 1 ? shape[j].total : all ? 0 : shape[j].final;
            if (w->frequency[j][0] != last || w->frequency[j][1] != shape[j].total-last) abort();
        }
        outputs += w->outputs;
    }
    uint64_t words = hybrid ? (prompt == 1 ? 0 : (all ? 204672*prompt : 151872*prompt))
                            : (all ? 204672*prompt : 151872*prompt+52800);
    if (outputs != (custom ? words : 0)) abort();
}

void pool_warm(struct llama_context *ctx, struct llama_batch_ext *batch) {
    llama_batch_ext_clear(batch);
    for (int i = 0; i < 3; ++i) {
        llama_pos pos = i;
        if (llama_batch_ext_add_token(batch, 0, i+1) != i ||
            !llama_batch_ext_set_pos(batch, i, &pos) ||
            !llama_batch_ext_set_output_logits(batch, i, true)) abort();
    }
    matrix_select('2');
    if (llama_process(ctx, LLAMA_PROCESS_TYPE_DECODE, batch)) abort();
    llama_synchronize(ctx);
    matrix_verify(3, 0, 1, 0);
    llama_memory_clear(llama_get_memory(ctx), true);
    for (int j = 0; j < count; ++j) {
        for (int k = 0; k < j; ++k) if (worker[j].tid == worker[k].tid) abort();
        pin(worker+j);
    }
    if (worker[0].tid != gettid()) abort();
}
