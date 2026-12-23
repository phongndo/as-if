// Connects weights.h with ggml's repacking of matrices. Included by repack.cpp, which has included ggml's headers.
#pragma once

#include "weights.h"

#include "quants.h"

namespace ggml::cpu::repack {

class one_order_traits : public tensor_traits_base {
    static constexpr int Q8_0_COLUMNS = 64, Q8_0_BLOCKS = 16; // of one round in the Q8_0 product

    const ggml_type type;
    const bool k_quant = type == GGML_TYPE_Q4_K || type == GGML_TYPE_Q6_K;
    const int  block = k_quant ? 256 : 32; // elements

  public:
    explicit one_order_traits(ggml_type t) : type(t) {}

    // Rows of experts, other types and other numbers of rows stay in ggml's layout and use vec_dot for every batch.
    static const ggml::cpu::tensor_traits * find(const ggml_tensor * t) {
        static const one_order_traits q4_0(GGML_TYPE_Q4_0), q8_0(GGML_TYPE_Q8_0), q4_k(GGML_TYPE_Q4_K), q6_k(GGML_TYPE_Q6_K);
        if (ggml_n_dims(t) != 2 || t->ne[1] % 16 != 0) { return nullptr; }
        switch (t->type) {
            case GGML_TYPE_Q4_0: return &q4_0;
            case GGML_TYPE_Q8_0: return &q8_0;
            case GGML_TYPE_Q4_K: return &q4_k;
            case GGML_TYPE_Q6_K: return &q6_k;
            default: return nullptr;
        }
    }

    int repack(ggml_tensor * t, const void * data, size_t size) override {
        const size_t row = ggml_row_size(type, t->ne[0]);
        const int    blocks = t->ne[0] / block;
        GGML_ASSERT(size == row * t->ne[1] && t->ne[1] % 16 == 0);
        for (int64_t r = 0; r < t->ne[1]; r += 16) {
            const uint8_t * s = (const uint8_t *) data + r * row;
            uint8_t * d = (uint8_t *) t->data + r * row;
            switch (type) {
                case GGML_TYPE_Q4_0: one_order::pack_rows<16>(s, row, blocks, d); break;
                case GGML_TYPE_Q8_0: one_order::pack_rows<32>(s, row, blocks, d); break;
                case GGML_TYPE_Q4_K: one_order::pack_rows_q4_k(s, row, blocks, d); break;
                default: one_order::pack_rows_q6_k(s, row, blocks, d); break;
            }
        }
        return 0;
    }

    bool work_size(int threads, const ggml_tensor * op, size_t & size) override {
        if (op->op != GGML_OP_MUL_MAT) { return false; }
        const int64_t k = op->src[1]->ne[0];
        size = 64 + GGML_PAD(ggml_nrows(op->src[1]) * column_bytes(k), 64) + threads * own_bytes(k);
        return true;
    }

    bool compute_forward(ggml_compute_params * params, ggml_tensor * op) override {
        if (op->op != GGML_OP_MUL_MAT) { return false; }
        const ggml_tensor * x = op->src[1];
        GGML_ASSERT(x->type == GGML_TYPE_F32 && x->ne[3] == 1);
        product p;
        p.k = x->ne[0], p.columns = ggml_nrows(x), p.blocks = p.k / block;
        p.w = (const uint8_t *) op->src[0]->data;
        p.panel = 16 * ggml_row_size(type, p.k), p.column = column_bytes(p.k);
        p.packed = (char *) GGML_PAD((uintptr_t) params->wdata, 64);
        p.own = p.packed + GGML_PAD(p.columns * p.column, 64) + params->ith * own_bytes(p.k);
        p.op = op;
        for (int64_t g = params->ith; g * one_order::COLUMNS < p.columns; g += params->nth) { pack_columns(p, g * one_order::COLUMNS); }

        // Threads take chunks of panels, about four per thread.
        const int64_t panels = op->src[0]->ne[1] / 16, unit = type == GGML_TYPE_Q8_0 ? 3 : p.columns == 1 ? 2 : 1;
        const int64_t units = (panels + unit - 1) / unit, chunks = params->nth == 1 ? 1 : MIN(units, (int64_t) params->nth * 4);
        const int64_t step = (units + chunks - 1) / chunks * unit;
        if (params->ith == 0) { ggml_threadpool_chunk_set(params->threadpool, params->nth); }
        ggml_barrier(params->threadpool);
        for (int64_t c = params->ith; c < chunks; c = ggml_threadpool_chunk_add(params->threadpool, 1)) {
            const int64_t from = MIN(panels, c * step), to = MIN(panels, (c + 1) * step);
            if (type == GGML_TYPE_Q8_0) { multiply_q8_0(p, from, to); } else { multiply(p, from, to); }
        }
        return true;
    }

  private:
    struct product {
        const ggml_tensor * op;
        const uint8_t * w;
        char * packed, * own; // all packed columns, and room for this thread
        int64_t k, columns, blocks;
        size_t  panel, column; // bytes

        const float * in(int64_t c) const {
            const ggml_tensor * x = op->src[1];
            return (const float *) ((const char *) x->data + c % x->ne[1] * x->nb[1] + c / x->ne[1] * x->nb[2]);
        }
        float * out(int64_t c) const { return (float *) ((char *) op->data + c % op->ne[1] * op->nb[1] + c / op->ne[1] * op->nb[2]); }
    };

    ggml_type column_type() const { return k_quant ? GGML_TYPE_Q8_K : GGML_TYPE_Q8_0; }

    // Bytes of one packed column: codes, scales and sums. Q8_0 has a flag for a code of -128 at the end.
    size_t column_bytes(int64_t k) const {
        const size_t blocks = k / block;
        switch (type) {
            case GGML_TYPE_Q4_0: return blocks * (32 + 4 + 4);
            case GGML_TYPE_Q8_0: return blocks * (32 + 32 + 4) + 4;
            case GGML_TYPE_Q4_K: return blocks * (256 + 4 + 16);
            default: return blocks * (256 + 4 + 64);
        }
    }
    // Room for a thread: quantized rows of one group of columns, then what the product needs
    size_t own_bytes(int64_t k) const {
        size_t s = one_order::COLUMNS * ggml_row_size(column_type(), k);
        if (type == GGML_TYPE_Q8_0) { s = MAX(s, Q8_0_COLUMNS * 3 * 8 * sizeof(__m512)); }
        if (type == GGML_TYPE_Q4_K) { s = MAX(s, k / 256 * sizeof(one_order::scales_q4_k)); }
        return GGML_PAD(s, 64);
    }

    // Quantizes and packs the group of columns that starts at `first`
    void pack_columns(const product & p, int64_t first) const {
        const int    C = MIN((int64_t) one_order::COLUMNS, p.columns - first), blocks = p.blocks;
        const size_t row = ggml_row_size(column_type(), p.k);
        const uint8_t * rows[one_order::COLUMNS];
        for (int c = 0; c < C; c++) {
            uint8_t * y = (uint8_t *) p.own + c * row;
            rows[c] = y;
            if (!(k_quant && one_order::quantize_q8_k(p.in(first + c), y, p.k))) {
                ggml_get_type_traits_cpu(column_type())->from_float(p.in(first + c), y, p.k);
            }
        }
        char * a = p.packed + first * p.column;
        if (type == GGML_TYPE_Q8_0) {
            for (int c = 0; c < C; c++, a += p.column) {
                const int32_t wraps = one_order::pack_column_q8_0(rows[c], blocks, (int8_t *) a, (float *) (a + blocks * 64), (int32_t *) (a + blocks * 32));
                memcpy(a + blocks * 68, &wraps, 4);
            }
        } else if (type == GGML_TYPE_Q4_0) {
            one_order::pack_columns_q4_0(rows, C, blocks, (int8_t *) a, (float *) (a + C * blocks * 32), (int32_t *) (a + C * blocks * 36));
        } else {
            one_order::pack_columns_k(type == GGML_TYPE_Q6_K, rows, C, blocks, (int32_t *) a, (float *) (a + C * blocks * 256), (int32_t *) (a + C * blocks * 260));
        }
    }

    // Q4_0, Q4_K, Q6_K: panels [from, to) and all columns, in groups that fit the L2 cache
    void multiply(const product & p, int64_t from, int64_t to) const {
        const int64_t groups = MAX((int64_t) 1, (int64_t) (512 * 1024 / (one_order::COLUMNS * p.column))), step = groups * one_order::COLUMNS;
        const int     blocks = p.blocks;
        for (int64_t first = 0; first < p.columns; first += step) {
            for (int64_t r = from; r < to; r++) {
                const uint8_t * w = p.w + r * p.panel;
                if (type == GGML_TYPE_Q4_0 && p.columns == 1 && r + 1 < to) {
                    one_order::tile_q4_0_two(blocks, w, p.panel, (const int8_t *) p.packed, (const float *) (p.packed + blocks * 32),
                                             (const int32_t *) (p.packed + blocks * 36), p.out(0) + r * 16);
                    r++;
                    continue;
                }
                one_order::scales_q4_k * ready = type == GGML_TYPE_Q4_K && p.columns > 1 ? (one_order::scales_q4_k *) p.own : nullptr;
                for (int b = 0; ready && b < blocks; b++) { one_order::unpack_scales(w + b * one_order::Q4_K_PANEL + 2048, ready + b); }
                for (int64_t c = first; c < MIN(p.columns, first + step); c += one_order::COLUMNS) {
                    const int    C = MIN((int64_t) one_order::COLUMNS, p.columns - c);
                    const char * a = p.packed + c * p.column;
                    float * out[one_order::COLUMNS];
                    for (int i = 0; i < C; i++) { out[i] = p.out(c + i) + r * 16; }
                    if (type == GGML_TYPE_Q4_0) {
                        one_order::TILES_Q4_0[C](blocks, w, (const int8_t *) a, (const float *) (a + C * blocks * 32), (const int32_t *) (a + C * blocks * 36), out);
                    } else {
                        (type == GGML_TYPE_Q4_K ? one_order::TILES_Q4_K : one_order::TILES_Q6_K)[C](
                            blocks, w, ready, (const int32_t *) a, (const float *) (a + C * blocks * 256), (const int32_t *) (a + C * blocks * 260), out);
                    }
                }
            }
        }
    }

    // Q8_0: three panels at a time, 64 columns and 16 blocks per round. The chains wait in `own` between rounds.
    void multiply_q8_0(const product & p, int64_t from, int64_t to) const {
        const int blocks = p.blocks, step = p.columns < 4 ? blocks : Q8_0_BLOCKS;
        __m512 * chains = (__m512 *) p.own;
        for (int64_t r = from; r < to; r += 3) {
            const int       R = MIN((int64_t) 3, to - r);
            const uint8_t * w = p.w + r * p.panel;
            for (int64_t first = 0; first < p.columns; first += Q8_0_COLUMNS) {
                const int n = MIN((int64_t) Q8_0_COLUMNS, p.columns - first);
                memset(chains, 0, (size_t) n * R * 8 * sizeof(__m512));
                for (int b = 0; b < blocks; b += step) {
                    for (int c = 0; c < n; c++) {
                        const char * a = p.packed + (first + c) * p.column;
                        const auto tile = R == 3 ? one_order::tile_q8_0<3> : R == 2 ? one_order::tile_q8_0<2> : one_order::tile_q8_0<1>;
                        tile(blocks, b, MIN(blocks, b + step), w, p.panel, (const int8_t *) a, (const float *) (a + blocks * 64), (const int32_t *) (a + blocks * 32), chains + c * R * 8);
                    }
                }
                for (int i = 0; i < n * R; i++) { _mm512_storeu_ps(p.out(first + i / R) + (r + i % R) * 16, one_order::sum_chains(chains + i * 8)); }
            }
            for (int64_t c = 0; c < p.columns; c++) {
                const char * a = p.packed + c * p.column;
                int32_t wraps;
                memcpy(&wraps, a + blocks * 68, 4);
                if (wraps) { repeat_q8_0(p, w, a, R, p.out(c) + r * 16); }
            }
        }
    }

    // A column with a code of -128: rebuild both rows and let ggml's vec_dot give the words
    static void repeat_q8_0(const product & p, const uint8_t * w, const char * a, int R, float * out) {
        const int64_t blocks = p.blocks, size = one_order::Q8_0_SOURCE;
        std::vector<uint8_t> x(blocks * size), y(blocks * size);
        for (int64_t b = 0; b < blocks; b++) {
            const ggml_fp16_t d = GGML_CPU_FP32_TO_FP16(((const float *) (a + blocks * 64))[b]);
            memcpy(&y[b * size], &d, 2);
            memcpy(&y[b * size + 2], a + b * 32, 32);
        }
        for (int r = 0; r < R * 16; r++) {
            const uint8_t * s = w + r / 16 * p.panel;
            for (int64_t b = 0; b < blocks; b++) {
                memcpy(&x[b * size], s + blocks * 512 + b * 32 + r % 16 * 2, 2);
                for (int i = 0; i < 32; i++) { x[b * size + 2 + i] = s[b * 512 + i / 4 * 64 + r % 16 * 4 + i % 4] ^ 0x80; }
            }
            ggml_vec_dot_q8_0_q8_0(blocks * 32, out + r, 0, x.data(), 0, y.data(), 0, 1);
        }
    }
};

} // namespace ggml::cpu::repack
