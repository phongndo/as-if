/* Exact NVFP4 matrix-vector product before tensor-wide scaling.
 * Each argument supplies one unsigned finite E4M3FN scale (0..126)
 * per 16 E2M1 values. External blocks consist of the scale byte then
 * eight bytes of consecutive nibbles, low nibble first. Rows are
 * contiguous. Neither the packing nor the kernels quantize any inputs.
 *
 * Each signed integer result counts units of 2^-20. Collapse both
 * zero signs. Conversion to binary32 uses one nearest-even rounding.
 * See AsIf/Optimizations/NV{Block,Grid,Split,Nibble}.lean.
 */
#ifndef ASIF_NVFP4_H
#define ASIF_NVFP4_H
#include <stddef.h>
#include <stdint.h>

enum { ASIF_NV_MAX_BLOCKS = 256, ASIF_NV_ROWS = 16, ASIF_NV_BYTES = 9 };

static inline unsigned asif_nv_mant(unsigned s) {
    return s < 8 ? s : 8 + (s & 7);
}
static inline unsigned asif_nv_shift(unsigned s) {
    return s < 16 ? 0 : (s >> 3) - 1;
}

static inline unsigned asif_nv_abs(unsigned q) {
    static const uint8_t magnitude[8] = {0, 1, 2, 3, 4, 6, 8, 12};
    return magnitude[q & 7];
}

static inline unsigned asif_nv_code(const uint8_t *p, unsigned j) {
    return (p[1 + j / 2] >> (4 * (j % 2))) & 15u;
}

/* Validated views. The caller owns all storage. Preserve the bytes and
 * metadata together, including the bounds used to select the fast path.
 * Input, storage and output objects must be disjoint. */
typedef struct {
    const uint8_t *packed;
    size_t rows;
    unsigned blocks, drop;
    uint64_t l1;
} AsIfNVMatrix;

typedef struct {
    uint32_t mag[4], sign[4], shift;
} AsIfNVGroup;

typedef struct {
    unsigned blocks, drop, peak;
    AsIfNVGroup group[ASIF_NV_MAX_BLOCKS];
} AsIfNVVector;

static inline size_t asif_nv_bytes(size_t rows, unsigned blocks) {
    if (!rows || rows % ASIF_NV_ROWS || !blocks || blocks > ASIF_NV_MAX_BLOCKS ||
        rows > SIZE_MAX / (blocks * ASIF_NV_BYTES))
        return 0;
    return rows * blocks * ASIF_NV_BYTES;
}

/* Repack to the same byte count. Each 16-row tile has 128 bytes of
 * codes per block followed, after all blocks, by 16 scale bytes per
 * block. Separate streams keep the code vectors aligned when possible.
 * Compute a bound once across all rows, outside the per-token kernel. */
static inline int asif_nv_pack(AsIfNVMatrix *out, uint8_t *storage, size_t capacity,
                               const uint8_t *in, size_t len, size_t rows, unsigned blocks) {
    out->packed = NULL;
    if (!storage || !in || !len || len != asif_nv_bytes(rows, blocks) || capacity < len)
        return 0;
    unsigned drop = 14;
    uint64_t max_l1 = 0;
    for (size_t row = 0; row < rows; ++row) {
        uint8_t *tile = storage + (row / 16) * (144 * blocks);
        unsigned i = (unsigned)(row % 16);
        uint64_t l1 = 0;
        for (unsigned b = 0; b < blocks; ++b, in += 9) {
            if (in[0] > 126)
                return 0;
            unsigned m = asif_nv_mant(in[0]), e = asif_nv_shift(in[0]);
            if (m && e < drop)
                drop = e;
            tile[128 * blocks + 16 * b + i] = (uint8_t)(m | (e << 4));
            unsigned raw = 0;
            for (unsigned h = 0; h < 2; ++h)
                for (unsigned j = 0; j < 4; ++j) {
                    unsigned q = asif_nv_code(in, 8 * h + j);
                    unsigned r = asif_nv_code(in, 8 * h + j + 4);
                    tile[128 * b + 64 * h + 4 * i + j] = (uint8_t)(q | (r << 4));
                    raw += asif_nv_abs(q) + asif_nv_abs(r);
                }
            l1 += (uint64_t)(raw * m) << e;
        }
        if (l1 > max_l1)
            max_l1 = l1;
    }
    out->packed = storage;
    out->rows = rows;
    out->blocks = blocks;
    out->drop = drop;
    out->l1 = max_l1 >> drop;
    return 1;
}

static inline int asif_nv_prepare(AsIfNVVector *out, const uint8_t *in, size_t len) {
    out->blocks = 0;
    if (!in || !len || len % 9 || len > 9 * ASIF_NV_MAX_BLOCKS)
        return 0;
    unsigned peak = 0, drop = 14;
    for (unsigned b = 0; b < len / 9; ++b, in += 9) {
        if (in[0] > 126)
            return 0;
        unsigned m = asif_nv_mant(in[0]), e = asif_nv_shift(in[0]);
        if (m && e < drop)
            drop = e;
        AsIfNVGroup *v = &out->group[b];
        v->shift = e;
        for (unsigned j = 0; j < 4; ++j) {
            uint32_t mag = 0, sign = 0;
            for (unsigned k = 0; k < 4; ++k) {
                unsigned q = asif_nv_code(in, 4 * j + k);
                unsigned a = asif_nv_abs(q) * m; /* at most 180 */
                if ((a << e) > peak)
                    peak = a << e;
                mag |= (uint32_t)a << (8 * k);
                sign |= (uint32_t)(q & 8) << (8 * k);
            }
            v->mag[j] = mag;
            v->sign[j] = sign;
        }
    }
    out->blocks = (unsigned)(len / 9);
    out->drop = drop;
    out->peak = peak >> drop;
    return 1;
}

/* A common weight exponent and a common activation exponent cancel
 * exactly. The product of normalized weight L1 and activation peak
 * bounds every partial sum, in every order. Even before normalization
 * this product fits in 55 bits at 256 blocks. */
static inline int asif_nv_narrow(const AsIfNVMatrix *w, const AsIfNVVector *x) {
    return w->packed && x->blocks == w->blocks && w->l1 * x->peak <= INT32_MAX;
}

#endif
