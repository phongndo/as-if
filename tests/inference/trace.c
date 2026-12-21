#define _POSIX_C_SOURCE 200809L
// Raw-word inference control for the pinned Q4_0 GGUF. No timers.
// Input: five uint32 arguments followed by tokens, see replay.py.
// Output: generated tokens, logits at every choice, complete K and V.
#ifdef COUNT_COLUMNS
#include "column_counts.h"
#endif
#include "../../kernels/x86_64/llm_smol.h"
#include <fenv.h>
#include "request.h"

static int emit(const void *p, size_t n) {
    return fwrite(p, sizeof(uint32_t), n, stdout) == n;
}

int main(int argc, char **argv) {
    SmolRequest input;
    if (argc != 2 || fegetround() != FE_TONEAREST || !smol_request(&input)) return 2;
    const uint32_t *tokens = input.tokens;
    uint32_t generated[128];
    unsigned p = input.length, g = input.count, stride = input.stride;
    unsigned threads = input.threads, chunk = input.chunk;
#ifdef COUNT_COLUMNS
    if (threads != 1) return 2;
#endif
    AsIfSmolModel m;
    if (asif_smol_load_gguf(argv[1], &m)) return 2;
    int status = 2;
    AsIfPool *pool = NULL;
    float *k = NULL, *v = NULL, *logits = NULL;
    if (m.n_layers != 30 || m.D != 576 || m.D_ff != 1536 || m.vocab != 49152 ||
        m.n_heads != 9 || m.n_heads_kv != 3 || m.d_head != 64) goto done;
    size_t kv = (size_t)m.n_layers * m.n_heads_kv * stride * m.d_head;
    size_t scores = (size_t)g * m.vocab;
    k = calloc(kv, sizeof(float));
    v = calloc(kv, sizeof(float));
    logits = malloc(scores * sizeof(float));
    if (!k || !v || !logits) goto done;
    memset(logits, 0xff, scores * sizeof(float));
    if (threads > 1 && !(pool = asif_pool_create(threads))) goto done;

    if (!chunk) {
        for (unsigned i = 0; i < p; ++i)
            generated[0] = asif_smol_forward_token(&m, i, tokens[i], stride, k, v,
                                                  i+1 == p ? logits : NULL, pool);
    } else {
        for (unsigned i = 0; i < p; i += chunk) {
            unsigned b = p-i < chunk ? p-i : chunk;
            float *out = ASIF_SMOL_PRUNE_LAST && i+b < p ? NULL : logits;
            generated[0] = asif_smol_prefill_batch(&m, i, tokens+i, b, stride, k, v, out, pool);
        }
    }
    for (unsigned i = 1; i < g; ++i) {
        if (generated[i-1] >= m.vocab) goto done;
        generated[i] = asif_smol_forward_token(&m, p+i-1, generated[i-1], stride, k, v,
                                               logits + (size_t)i*m.vocab, pool);
    }
    for (size_t i = 0; i < scores; ++i)
        if (!isfinite(logits[i])) goto done;
    for (size_t i = 0; i < kv; ++i) {
        if (!isfinite(k[i]) || !isfinite(v[i])) goto done;
        if (i/64 % stride >= p+g-1 && (asif_f32_to_u32(k[i]) || asif_f32_to_u32(v[i])))
            goto done;
    }
#ifdef COUNT_COLUMNS
    if (!column_counts(p, g, chunk, ASIF_SMOL_PRUNE_LAST)) goto done;
#endif
    if (emit(generated,g) && emit(logits,scores) && emit(k,kv) && emit(v,kv) &&
        !fflush(stdout)) status = 0;
done:
    if (pool && asif_pool_destroy(pool)) status = 2;
    free(k);
    free(v);
    free(logits);
    asif_smol_free(&m);
    return status;
}
