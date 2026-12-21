/* Shared readback writer for the Vulkan and Metal test drivers. */
#ifndef ASIF_INFERENCE_WORDS_H
#define ASIF_INFERENCE_WORDS_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "request.h"

/* The ordinary invocation retains the fixed prompt and hash checks.
 * --trace PATH --request accepts a sequential test case on stdin.
 * The caller compares that trace with the corresponding CPU control. */
static inline const char *smol_gpu_arguments(int argc, char **argv, int first,
                                              SmolRequest *r, int *custom) {
    *custom = argc == first + 3 && !strcmp(argv[first + 2], "--request");
    if (argc > first && ((!*custom && argc != first + 2) ||
                         strcmp(argv[first], "--trace"))) exit(2);
    if (*custom && (!smol_request(r) || r->threads != 1 || r->chunk)) exit(2);
    return argc > first ? argv[first + 1] : NULL;
}

static const SmolRequest smol_demo = {
    41, 24, 65, 1, 0,
    {788, 6530, 28, 253, 9552, 1230, 314, 253, 1782, 1230, 2852, 670, 216, 33,
     338, 553, 787, 2731, 3044, 40520, 550, 670, 216, 33, 284, 2581, 30, 330,
     1782, 1230, 2852, 670, 216, 33, 338, 314, 441, 9552, 314, 1217, 253}
};

static float *smol_trace_start(size_t count, size_t vocab) {
    if (!count || count > 128 || vocab != 49152) exit(2);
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
        layers != 30 || !width || width % (3*64*4) || stride < width) exit(2);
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
