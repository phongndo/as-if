// One order of additions for every batch. For ggml's CPU backend with AVX-512 (VNNI, BF16).
//
// Contract: the words of a row depend only on the row, the weights and the visible cells in list order.
// They do not depend on the other rows of the batch, on the micro-batch, on the number of
// sequences or threads, on the padding of the KV cache, or on cells that the row may not see.
//
// Who keeps it, and how:
//
//   Flash attention          attention.h. A score is a dot product with 16 lanes and a fixed sum of the
//                            lanes. The sum of the softmax is an integer in units of 2^-40, so it has no
//                            order. A value is one chain of fused additions over the cells in list order.
//                            A dot-product kernel serves few queries and an outer-product kernel many.
//                            Both give each number the same additions.
//   Q4_0, Q8_0, Q4_K, Q6_K   weights.h. 16 matrix rows side by side, one chain per row and column.
//                            The same kernel serves 1 to 12 columns.
//   F32, F16, BF16           tinyBLAS (llamafile/sgemm.cpp) also for one column, where ggml calls vec_dot.
//   Norms, RoPE, SiLU, sums  unchanged. ggml computes them row by row.
//   List of cells            llama-kv-cells.h sorts the cells of several sequences by position.
//
// Where the fast path does not apply, one slower path serves every batch size:
//
//   Attention with ALiBi, a clamp, sinks or extra key-value pairs, a head size that is no multiple of 16,
//   or keys and values in a type other than F32 and F16: ggml's one-query path, without tiles and
//   without its split over the threads.
//   Weights of experts (3-D), other quantized types, and matrices whose number of rows is no
//   multiple of 16: ggml's vec_dot, without repacking and without the tiled K-quant path.
//
// Not covered: a NaN or an infinity among the keys, values or scores. It can reach another query
// of the same tile through a hidden cell, as in ggml's tiled path. After a part of a sequence was
// removed from a cache with one stream per sequence, the cells keep the order of the cache.
//
// Switch: the environment variable GGML_CPU_ONE_ORDER=1. Without it every path is ggml's own.
//
// Sources. Written for this study, except where a comment says "from ggml" or "as in ggml":
// Copyright (c) 2023-2026 The ggml authors, MIT license (notices/ggml.txt).
#pragma once

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

struct ggml_tensor;

// Defined in ops.cpp
int    ggml_cpu_one_order(void);                                                  // is the switch on?
size_t ggml_one_order_attention_work(const struct ggml_tensor * op, int threads); // bytes of the work buffer

#ifdef __cplusplus
}
#endif
