/* Shared readback writer for the fixed Vulkan and Metal test drivers. */
#ifndef ASIF_INFERENCE_WORDS_H
#define ASIF_INFERENCE_WORDS_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static float *smol_trace_start(size_t count, size_t vocab) {
    if (count != 24 || vocab != 49152) exit(2);
    float *scores = malloc(count * vocab * sizeof(float));
    if (!scores) exit(2);
    return scores;
}

static void smol_trace_save(const char *path, const uint32_t *tokens,
                            float *scores, size_t count, size_t vocab,
                            const void *key, const void *value,
                            size_t layers, size_t width, size_t stride) {
    const uint32_t one = 1;
    if (*(const unsigned char *)&one != 1 || sizeof(float) != sizeof(one) ||
        layers != 30 || width != 3*65*64*4 || stride < width) exit(2);
    FILE *out = fopen(path, "wb");
    if (!out) { perror(path); exit(2); }
    int ok = fwrite(tokens, sizeof(*tokens), count, out) == count &&
             fwrite(scores, sizeof(*scores), count*vocab, out) == count*vocab;
    free(scores);
    const void *planes[] = {key, value};
    for (int p = 0; p < 2; ++p) {
        const uint8_t *bytes = planes[p];
        for (size_t i = 0; i < layers; ++i)
            if (fwrite(bytes + i*stride, 1, width, out) != width) ok = 0;
    }
    if (fclose(out) || !ok) {
        fprintf(stderr, "could not write full trace %s\n", path);
        exit(2);
    }
}
#endif
