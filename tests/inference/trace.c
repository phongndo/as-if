#define _POSIX_C_SOURCE 200809L
// Raw-word inference control for the pinned Q4_0 GGUF. No timers.
// Input: five uint32 arguments followed by tokens, see replay.py.
// Output: generated tokens, logits at every choice, complete K and V.
#include "../../kernels/x86_64/llm_smol.h"
#include <fenv.h>

static int get_words(uint32_t *p, size_t n) {
    return fread(p, sizeof(*p), n, stdin) == n;
}

static int emit(const void *p, size_t n) {
    return fwrite(p, sizeof(uint32_t), n, stdout) == n;
}

int main(int argc, char **argv) {
    const uint32_t one = 1;
    if (argc != 2 || *(const unsigned char *)&one != 1 || fegetround() != FE_TONEAREST)
        return 2;
    uint32_t args[5], tokens[512], generated[128];
    if (!get_words(args, 5)) return 2;
    unsigned p = args[0], g = args[1], stride = args[2], threads = args[3], chunk = args[4];
    if (!p || p > 512 || !g || g > 128 || stride < p + g - 1 || stride > 1024 ||
        !threads || threads > 16 || chunk > p || !get_words(tokens, p) ||
        fgetc(stdin) != EOF || ferror(stdin))
        return 2;
    AsIfSmolModel m;
    if (asif_smol_load_gguf(argv[1], &m)) return 2;
    int status = 2;
    AsIfPool *pool = NULL;
    float *k = NULL, *v = NULL, *logits = NULL;
    if (m.n_layers != 30 || m.D != 576 || m.D_ff != 1536 || m.vocab != 49152 ||
        m.n_heads != 9 || m.n_heads_kv != 3 || m.d_head != 64) goto done;
    for (unsigned i = 0; i < p; ++i)
        if (tokens[i] >= m.vocab) goto done;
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
            generated[0] = asif_smol_prefill_batch(&m, i, tokens+i, b, stride, k, v, logits, pool);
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
