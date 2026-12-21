/* NVFP4 by Q8_0, already quantized. Each row has a multiple of 64
 * values. One GGUF NVFP4 record has four unsigned E4M3FN scale bytes
 * then four sets of eight codes (each byte stores lanes j and j+8).
 * One Q8_0 record has a little-endian nonnegative finite half and
 * 32 signed bytes in [-127,127]. Reject negative zero scales.
 *
 * Input, output and scratch storage must be disjoint. Use the validated
 * matrix and vector only while their data and metadata are intact.
 * No allocation, encoding of activations or tensor-wide scaling here.
 */
#ifndef ASIF_NV_Q8_H
#define ASIF_NV_Q8_H
#include "nvfp4.h"
#include <string.h>

typedef enum {
    ASIF_NV_ARM4, /* full 16-product dot, four FMA lanes, pairwise fold */
    ASIF_NV_X86_8 /* four 4-product dots, two alternating sets of four lanes */
} AsIfNVOrder;

typedef struct {
    const uint8_t *packed;
    size_t rows;
    unsigned blocks;
} AsIfNVQ8Matrix;

typedef struct {
    int32_t raw[4], bias[4], total;
    float lifted;
} AsIfNVQ8Group;

typedef struct {
    unsigned blocks;
    AsIfNVQ8Group group[ASIF_NV_MAX_BLOCKS];
} AsIfNVQ8Vector;

/* The high byte fields of a normal half holding weight_scale/2.
 * Interpreting tag << 20 as binary32 removes a factor of 2^112.
 * Both lifted operands are normal or +0. See NVScale.lean. */
static inline uint8_t asif_nv_tag(unsigned s) {
    static const uint8_t tiny[8] = {0, 40, 48, 52, 56, 58, 60, 62};
    return s < 8 ? tiny[s] : (uint8_t)(s + 56);
}

static inline float asif_nv_lift_half(unsigned h) {
    if (h < 1024)
        return (float)h * 0x1p88f;
    uint32_t bits = (h << 13) + 0x70000000u;
    float v;
    memcpy(&v, &bits, 4);
    return v;
}

/* Reorder adjacent rows into a 16-row tile. Preserve code bytes
 * verbatim. Store 128 bytes of codes and 16 of tags per column block.
 * Advance a single pointer in the inner loop. */
static inline int asif_nv_q8_pack(AsIfNVQ8Matrix *out, uint8_t *storage, size_t capacity,
                                  const uint8_t *in, size_t len, size_t rows, unsigned blocks) {
    out->packed = NULL;
    if (!storage || !in || !len || blocks % 4 || len != asif_nv_bytes(rows, blocks) ||
        capacity < len)
        return 0;
    for (size_t i = 0; i < rows; ++i) {
        uint8_t *tile = storage + (i / 16) * (144 * blocks);
        unsigned r = (unsigned)(i % 16);
        for (unsigned b = 0; b < blocks; b += 4, in += 36)
            for (unsigned k = 0; k < 4; ++k) {
                uint8_t *p = tile + 144 * (b + k);
                if (in[k] > 126)
                    return 0;
                p[128 + r] = asif_nv_tag(in[k]);
                memcpy(p + 4 * r, in + 4 + 8 * k, 4);
                memcpy(p + 64 + 4 * r, in + 8 + 8 * k, 4);
            }
    }
    out->packed = storage;
    out->rows = rows;
    out->blocks = blocks;
    return 1;
}

/* Add 12 to every decoded weight in the shuffle table. Precompute
 * the matching offset over 4 or 16 signed activations once, outside
 * the row loop. Intermediates have magnitude <= 36*16*127. */
static inline int asif_nv_q8_prepare_with(AsIfNVQ8Vector *out, const uint8_t *in, size_t len,
                                          float (*decode)(unsigned)) {
    out->blocks = 0;
    if (!in || !len || len % 68 || len > 17 * ASIF_NV_MAX_BLOCKS)
        return 0;
    unsigned blocks = (unsigned)(len / 17);
    for (unsigned b = 0; b < blocks; ++b) {
        const uint8_t *p = in + (b / 2) * 34;
        unsigned h = p[0] + 256u * p[1];
        if (h >= 0x7c00)
            return 0;
        AsIfNVQ8Group *g = &out->group[b];
        g->lifted = decode(h);
        g->total = 0;
        p += 2 + 16 * (b % 2);
        for (unsigned j = 0; j < 4; ++j) {
            uint32_t raw = 0;
            int sum = 0;
            for (unsigned k = 0; k < 4; ++k) {
                unsigned u = *p++;
                if (u == 128)
                    return 0;
                raw |= (uint32_t)u << (8 * k);
                sum += (int)u - (u > 127 ? 256 : 0);
            }
            memcpy(&g->raw[j], &raw, 4);
            g->bias[j] = -12 * sum;
            g->total += g->bias[j];
        }
    }
    out->blocks = blocks;
    return 1;
}

static inline int asif_nv_q8_prepare(AsIfNVQ8Vector *out, const uint8_t *in, size_t len) {
    return asif_nv_q8_prepare_with(out, in, len, asif_nv_lift_half);
}

#endif
