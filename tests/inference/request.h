#ifndef ASIF_INFERENCE_REQUEST_H
#define ASIF_INFERENCE_REQUEST_H

#include <stdint.h>
#include <stdio.h>

/* Little-endian local test protocol, shared with replay.request(). */
typedef struct {
    uint32_t length, count, stride, threads, chunk;
    uint32_t tokens[512];
} SmolRequest;

static inline int smol_request(SmolRequest *r) {
    const uint32_t one = 1;
    uint32_t a[5];
    if (*(const unsigned char *)&one != 1 ||
        fread(a, sizeof(*a), 5, stdin) != 5) return 0;
    r->length = a[0];
    r->count = a[1];
    r->stride = a[2];
    r->threads = a[3];
    r->chunk = a[4];
    if (!r->length || r->length > 512 || !r->count || r->count > 128 ||
        r->stride < r->length + r->count - 1 || r->stride > 1024 ||
        !r->threads || r->threads > 16 || r->chunk > r->length ||
        fread(r->tokens, sizeof(*r->tokens), r->length, stdin) != r->length ||
        fgetc(stdin) != EOF || ferror(stdin)) return 0;
    for (unsigned i = 0; i < r->length; ++i)
        if (r->tokens[i] >= 49152) return 0;
    return 1;
}
#endif
