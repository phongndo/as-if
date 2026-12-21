#define _GNU_SOURCE
#include "clock.h"
#include "columns.h"
#include <fenv.h>
#include <immintrin.h>
#include <string.h>

static int correct_env(void) {
    unsigned mask = _MM_FLUSH_ZERO_MASK | _MM_DENORMALS_ZERO_MASK | _MM_ROUND_MASK;
    return fegetround() == FE_TONEAREST && !(_mm_getcsr() & mask);
}

static const ColumnArm *const arms[] = { &rows, &separate, &guarded };

typedef struct {
    const ColumnArm *api;
    void *model;
} Instance;

Instance *prepare(unsigned mode, const char *path, size_t *raw, size_t *packed) {
    if (!correct_env() || mode >= sizeof(arms) / sizeof(*arms) ||
        arms[mode]->layout != mode) return NULL;
    Instance *obj = malloc(sizeof(*obj));
    if (!obj) return NULL;
    obj->api = arms[mode];
    obj->model = obj->api->load(path, raw, packed);
    if (!obj->model) {
        free(obj);
        return NULL;
    }
    return obj;
}

void release(Instance *obj) {
    obj->api->drop(obj->model);
    free(obj);
}

/* Output format is the raw trace with no padding. The decode input is
 * the first sampled id followed by just the live 41-position cache.
 * Leave ALL destination words except this prefix poisoned. */
uint64_t measure(Instance *obj, int decode, const uint32_t *in, size_t ni,
                 uint32_t *out, size_t no, size_t reps) {
    unsigned count = decode ? STEPS : 1;
    size_t head = WIDTH * PROMPT;
    if (!correct_env() || reps != 1 || (unsigned)decode > 1 ||
        ni != (decode ? 1 + 2 * PLANES * head : PROMPT) ||
        no != count * (1 + VOCAB) + 2 * PLANES * (head + (decode ? STEPS * WIDTH : 0)))
        return 0;
    if (decode) {
        uint32_t *cache = out + count * (VOCAB + 1);
        for (size_t i = 0; i < 2 * PLANES; ++i)
            memcpy(cache + i * (head + STEPS * WIDTH), in + 1 + i * head,
                   head * sizeof(*in));
    }
    Forward run = decode ? obj->api->decode : obj->api->prefill;
    uint64_t start = ns();
    int ok = run(obj->model, in, out);
    uint64_t end = ns();
    return ok && end > start && correct_env() ? end - start : 0;
}
