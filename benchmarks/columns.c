#define _POSIX_C_SOURCE 200809L
#include "columns.h"
#include "../kernels/x86_64/llm_smol.h"
#include <fenv.h>

static void drop(void *model) {
    asif_smol_free(model);
    free(model);
}

static size_t packed(const AsIfQ4Packed *p, size_t m, size_t nb) {
    if (p->M != m || p->nb != nb || m % 16) abort();
#if ASIF_Q4_LAYOUT
    if (!p->columns.panels || p->panels16 || p->columns.M != m ||
        p->columns.nb != nb || !p->columns.fma_safe) abort();
    return m / 16 * nb * sizeof(*p->columns.panels);
#else
    if (!p->panels16) abort();
    return m / 16 * nb * sizeof(*p->panels16);
#endif
}

static void *load(const char *path, size_t *raw, size_t *storage) {
    AsIfSmolModel *m = calloc(1, sizeof(*m));
    if (!m || asif_smol_load_gguf(path, m)) {
        free(m);
        return NULL;
    }
    if (m->n_layers != 30 || m->D != 576 || m->D_ff != 1536 ||
        m->vocab != VOCAB || m->n_heads != 9 || m->n_heads_kv != 3 ||
        m->d_head != WIDTH || m->output_weight != m->token_embd) {
        drop(m);
        return NULL;
    }
    size_t bytes = packed(&m->P_output, VOCAB, 18);
    for (int i = 0; i < 30; ++i) {
        const AsIfSmolLayer *l = &m->layers[i];
        bytes += packed(&l->P_q, 576, 18) + packed(&l->P_k, 192, 18)
               + packed(&l->P_v, 192, 18) + packed(&l->P_o, 576, 18)
               + packed(&l->P_gate, 1536, 18) + packed(&l->P_up, 1536, 18)
               + packed(&l->P_down, 576, 48);
    }
    *storage = bytes;
    *raw = (VOCAB * 18 + 30 * (2 * 576 * 18 + 2 * 192 * 18 +
            2 * 1536 * 18 + 576 * 48)) * sizeof(AsIfQ4Block);
    return m;
}

static int prefill(void *m, const uint32_t *ids, uint32_t *dst) {
    float *logits = (float *)(dst + 1);
    float *k = logits + VOCAB;
    float *v = k + PLANES * PROMPT * WIDTH;
    *dst = asif_smol_prefill_batch(m, 0, ids, PROMPT, PROMPT, k, v, logits, NULL);
    return *dst < VOCAB;
}

static int decode(void *m, const uint32_t *ids, uint32_t *dst) {
    float *logits = (float *)(dst + STEPS);
    float *k = logits + STEPS * VOCAB;
    float *v = k + PLANES * (PROMPT + STEPS) * WIDTH;
    uint32_t token = *ids;
    for (unsigned i = 0; i < STEPS; ++i) {
        if (token >= VOCAB) return 0;
        token = asif_smol_forward_token(m, PROMPT + i, token, PROMPT + STEPS,
                                       k, v, logits + i * VOCAB, NULL);
        dst[i] = token;
    }
    return token < VOCAB;
}

const ColumnArm ARM = { ASIF_Q4_LAYOUT, load, drop, prefill, decode };
