#define _POSIX_C_SOURCE 200809L
/* Local experiments only. The caller pins the GGUF and authenticates the
 * source trace. Frames contain live length, token to consume, compact K, V.
 * Return the next greedy ID, score row and just the two freshly appended
 * rows in the same layout as trace.c with count=stride=1. */
#include "../../kernels/x86_64/llm_smol.h"
#include <fenv.h>

enum { HEADS = 30*3, W = 64, MAX_LIVE = 1023, VOCAB = 49152 };

static int step(const AsIfSmolModel *model, uint32_t n, uint32_t token) {
    if (!n || n > MAX_LIVE || token >= VOCAB) return 0;
    const size_t bytes = sizeof(float), rows = HEADS*W;
    const size_t live = rows*n, stride = n+1;
    float *prefix = malloc(2*live*bytes);
    float *kv = malloc(2*rows*stride*bytes);
    float *scores = malloc(VOCAB*bytes);
    int ok = 0;
    if (!prefix || !kv || !scores) goto done;
    if (fread(prefix, bytes, 2*live, stdin) != 2*live) goto done;
    for (size_t j = 0; j < 2*live; ++j)
        if (!isfinite(prefix[j])) goto done;
    memset(scores, 0xff, VOCAB*bytes);
    memset(kv, 0xff, 2*rows*stride*bytes);
    for (size_t h = 0; h < 2*HEADS; ++h)
        memcpy(kv+h*stride*W, prefix+h*n*W, n*W*bytes);
    uint32_t id = asif_smol_forward_token(model, n, token, stride, kv,
                                         kv+rows*stride, scores, NULL);
    if (id >= VOCAB) goto done;
    for (size_t j = 0; j < VOCAB; ++j)
        if (!isfinite(scores[j])) goto done;
    for (size_t h = 0; h < 2*HEADS; ++h) {
        const float *data = kv+h*stride*W;
        if (memcmp(data, prefix+h*n*W, n*W*bytes)) goto done;
        for (size_t j = 0; j < W; ++j)
            if (!isfinite(data[n*W+j])) goto done;
    }
    if (fwrite(&id, sizeof(id), 1, stdout) != 1 ||
        fwrite(scores, bytes, VOCAB, stdout) != VOCAB) goto done;
    for (size_t h = 0; h < 2*HEADS; ++h)
        if (fwrite(kv+(h*stride+n)*W, bytes, W, stdout) != W) goto done;
    ok = fflush(stdout) == 0;
done:
    free(prefix);
    free(kv);
    free(scores);
    return ok;
}

int main(int argc, char **argv) {
    AsIfSmolModel model;
    uint32_t one = 1;
    if (argc != 2 || *(const uint8_t *)&one != 1 || fegetround() != FE_TONEAREST ||
        asif_smol_load_gguf(argv[1], &model)) return 2;
    int rc = 2;
    if (model.n_layers != 30 || model.n_heads_kv != 3 || model.d_head != W ||
        model.vocab != VOCAB || model.D != 576 || model.n_heads != 9 ||
        model.D_ff != 1536) goto done;
    for (;;) {
        uint32_t header[2];
        size_t got = fread(header, 1, sizeof header, stdin);
        if (!got && feof(stdin) && !ferror(stdin)) break;
        if (got != sizeof header || !step(&model,header[0],header[1])) goto done;
        rc = 0;
    }
    asif_smol_free(&model);
    return rc;
done:
    asif_smol_free(&model);
    return 2;
}
