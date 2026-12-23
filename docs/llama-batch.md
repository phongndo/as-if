# llama.cpp: the same logits in every batch

[Patch](../benchmarks/llama_batch/one_order.patch) ·
[Attention](../benchmarks/llama_batch/attention.h) ·
[Weights](../benchmarks/llama_batch/weights.h) ·
[Proof](../AsIf/Optimizations/BatchOrder.lean) ·
[Tests](../tests/kernels/llama_batch.py) ·
[Plan](../benchmarks/llama-batch-plan.md) ·
[Evidence](../benchmarks/llama_batch_evidence.py)

llama.cpp computes other logits for the same text when other requests share its batch, when the
prompt arrives in other pieces, or when it runs with another number of threads. With this patch and
`GGML_CPU_ONE_ORDER=1` they stay the same words, and on Qwen3-8B and Qwen2.5-1.5B in Q4_K_M no request
was more than ⟨5%⟩ slower than stock with 8 threads. **ik_llama.cpp is faster on long prompts**: there the patch reaches
⟨0.7 to 0.8⟩ of its speed. ik_llama.cpp changes its words too, and for large batches it computes with other weights.

On a CPU the reason is not a race. Different batch sizes take different kernels, and these add in
different orders. The patch gives every row one order.

**What a user notices.** A server answers the same request differently under load, also at temperature 0.
Regenerating after a prompt cache hit can give another text. An evaluation changes with `-ub` or `-t`. The
effect is rounding, not lost quality: the most likely token changed at ⟨C⟩ of ⟨P⟩ positions. But one changed token
changes the rest of the answer. A user who runs one sequence with fixed settings sees none of this.

## Two claims

**1. The property, at no loss of more than 5% against stock.** The words of a row depend only on the row, the
weights and the visible cells in list order. Every logit was equal in all ⟨132⟩ comparisons: 1 to 512 tokens
per call, 1 to 16 threads, 1 to 4 sequences, two kinds of cache, six files. Stock differs in ⟨100⟩ of them.
The speed was measured with 8 threads and with one. The groups with 16 threads were not completed.

**2. The kernels are faster than stock on prompts.** This gain is not a merit of the property. It comes from kernels
for 16 matrix rows, a faster attention and prefetching. Stock could take all of them and stay as it is. Without them
the property costs ⟨20 to 40%⟩ of a long prompt, the last row of the table.

Speed on the two larger models, both sessions, Ryzen 9 9950X, 8 threads:

| Against | Its words | Prompt, 40 tokens | Prompt, 512 and 2,048 | Decode |
|---|---|---:|---:|---:|
| Stock | Change | ⟨a⟩ | ⟨b⟩ | ⟨c⟩ |
| ik_llama.cpp | Change, and other weights for large batches | ⟨d⟩ | **⟨e⟩** | **⟨f⟩** |
| Stock with a micro-batch of one token | Equal for one sequence and one number of threads | | ⟨x⟩ | |
| The property without new kernels, against stock | Equal | ⟨g⟩ | **⟨h⟩** | ⟨i⟩ |

ik_llama.cpp rounds Q4_K and Q6_K weights a second time for large batches, to 8 bits with one scale per 256 weights
(`iqk_convert_q4_k_r4_q8_k_r16` in `iqk_gemm_kquants.cpp` at `4c5bafb0`). Single tokens use the weights
of the file.

## Why stock changes words

All paths are in `ggml/src/ggml-cpu` at `0da96df54`:

| Operation | Depends on | Where |
|---|---|---|
| Flash attention | From 64 queries on, tiles of 64 cells with a running maximum and a sum per tile. Below, one pass over the cells | `ops.cpp`, `common.h` |
| Flash attention of a single query | From 512 cells on, the cells are split over the threads. So the words depend on the **number of threads**. The cache grows in steps of 256 cells, so this starts at position 256 | `ops.cpp` |
| Q4_K matrix | Groups of four columns take another kernel than the rest | `repack.cpp` |
| Q5_K, Q6_K matrix | Tiles from 8 columns on, `vec_dot` below | `tiled/tiled.cpp` |
| F32, F16, BF16 matrix | tinyBLAS from two columns on, `vec_dot` for one | `llamafile/sgemm.cpp` |
| Cells of several sequences | The order in which the cells were filled | `llama-kv-cells.h` |

Norms, RoPE, activations and sums work row by row. Q4_0 and Q8_0 matrices give the same words on
all paths, so only attention changes these models.

## What the patch does

One switch, read once. Without it every path is stock's.

- **Attention.** A score is a dot product with 16 lanes and a fixed sum of the lanes. For many queries an
  outer-product kernel gives every lane the same additions. The softmax adds its weights as integers in
  units of 2⁻⁴⁰, which have no order. A value is one chain of fused additions over the cells in list
  order. Cells that a row may not see add +0 and change nothing.
- **Q4_0, Q8_0, Q4_K, Q6_K.** Sixteen matrix rows form a panel, with one chain per row and column. The same
  kernel serves 1 to 12 columns.
- **F32, F16, BF16.** tinyBLAS also takes a single column.
- **Cells** of a unified cache are sorted by position.

Where this does not apply, one slower path serves every batch size: attention with ALiBi, a clamp, sinks
or a head size that is no multiple of 16, and matrices of other types, of experts, or with a number of rows
that is no multiple of 16. The [header](../benchmarks/llama_batch/one_order.h) lists them. The speed of these paths
is not measured, and prompts probably lose there.

The words are not stock's. They are another rounding of the same formulas.

## Correctness

[`BatchOrder.lean`](../AsIf/Optimizations/BatchOrder.lean) models an implementation as a **plan**: which kernels, and how
it splits rows, cells and elements into blocks, tiles, slices and chunks.

| Theorem | Says |
|---|---|
| `one_order` | **The contract.** The same query with the same visible cells in the same order gives the same word in any two batches, at any place in them, with any two plans |
| `plan_eq` | Every plan gives an element the value of one formula, `Ops.row`, in which no other row and no split occurs |
| `lanes_eq` | The outer-product and the dot-product kernel give each lane of each query and cell the same chain of additions |
| `sum_eq`, `transpose_eq` | Both kernels sum the 16 lanes in the same tree, shuffle by shuffle |
| `values_eq` | Splitting queries, elements and cells changes no chain, if the tiles come in list order |
| `top_order` | The maximum may be taken in any order. Its zero may have either sign |
| `units`, `units_bound` | The integer sum of the softmax has no order. It cannot overflow with **fewer than 2²³ (8,388,608) cells** of weight at most one |
| `threads` | An accumulator that one thread owns ends as if this thread ran alone, for any interleaving |
| `visible_only` | Hidden cells do not matter, given the laws in `Lawful` |
| `binary` | Those laws for sums, proved for every IEEE format in rounding to nearest: +0 times a finite value changes at most the sign of a zero, and the last "+ 0" removes it |
| `reversed` | A witness in binary32: tiles in reverse order change a sum |

The theorems hold for any fused step, any addition and any exponential, because they are about the order.

**The proof does not cover** the C++: loads, pointers, masks, the conversion of F16, the choice of a path, and that the loops,
shuffles and chunks in the headers are the ones of the model. It does not compute the exponential. It assumes four facts
about a hidden cell and one about the exponential: the score is minus infinity, the maximum ignores that, its weight is +0 with zero units,
its key and value are finite, and a weight lies between 0 and 1. The matrix kernels follow the same argument, but their
integer dots and layouts are tested, not proved.

| Check | Covers | Does not cover |
|---|---|---|
| `llama_batch.py kernel`, exponential | **Every** binary32 number from −0 to −∞: the weight lies in [+0, 1], is 1 for a zero and +0 for −∞ | |
| `llama_batch.py kernel`, shapes | Attention, softmax and matrix products against scalar models of the order, built with GCC and Clang: random shapes, masks, holes, streams, 1 to 4 threads, F16 and F32, all four matrix types, a canary behind each work buffer | A sample. Finite scores and values |
| `llama_batch.py defects` | 16 planted errors, all caught | |
| `llama_batch.py grid` | Every logit of one sequence in 26 batch shapes for the four small files and 14 for the two larger ones, each against a reference shape. Stock must differ, or the check fails | One text per file, 640 or 400 positions |
| Timed sessions | The hash of every timed answer, equal for all measured numbers of threads | |

One wrong last bit in a single score per tile stayed invisible in one of seven grid shapes. So the kernel check
is the sharper one. CI checks the proof and the archives. The other checks need llama.cpp's sources and the models.

Two planted errors taught something. Cutting the small weights of the softmax instead of rounding them changed nothing in
120 shapes of attention. The check was too weak, and it now runs 300,000 rows of scores. Taking the *last* of two equal
magnitudes when a column is quantized changed nothing either, and there no check can help: it only flips the sign of the codes and of
their scale together, and the two signs cancel in every product.

## Speed

⟨Two sessions, on DATE and DATE, at revision R. Rejected: LIST.⟩ How many times as fast the patch is, both sessions,
with losses above 5% in bold:

| Model, threads | Against | p40 | p512 | p2048 | Decode |
|---|---|---:|---:|---:|---:|
| Qwen3-8B Q4_K_M, 8 | stock, **primary** | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| | ik (changes words) | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| Qwen2.5-1.5B Q4_K_M, 8 | stock, **primary** | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| | ik (changes words) | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| | minimal | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| | micro-batch 1 | | ⟨⟩ | | |
| Qwen2.5-1.5B, 1 | stock | ⟨⟩ | ⟨⟩ | | ⟨⟩ |
| SmolLM2-135M, 8: Q8_0, Q4_0, BF16, F16 | stock | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| 16 threads: 8B, 1.5B, 135M in Q8_0 and BF16 | stock | Not completed | | | |

**The groups with 16 threads were not completed**, so there is no claim about their speed. Every core then has a worker, and each
other process of the host disturbs one. ⟨20⟩ tries gave no result: three of each of the four groups as a whole, and ⟨eight⟩ of the
first round of the 8B model. The host rejected ⟨19⟩ of them, and one ended with its hold.

⟨The property: lowest 95% bound against 0.95. The kernels: lowest bound against 1.15. Losses, expected and not.⟩

## Limits

- One machine, with AVX-512, VNNI and BF16. There is no version for AVX2, AMX or Arm.
- Three models of three architectures. No model with experts, whose matrices take the slower path.
- Equal words need the same binary on the same kind of CPU. The patch does not make two machines agree.
- NaN and infinities among keys, values or scores are not covered. A NaN in a cell that a row may not see can reach
  that row, as in stock's tiles.
- After a part of a sequence was removed from a cache with one stream per sequence, its cells keep the
  order of the cache.
- The speed of several sequences at once is not measured. The grid checks their words.
- The work buffer of attention grows by the scores of a unit, up to 4 MiB per thread or 32 MiB in all.

## Prior work

The property and the cure are known on GPUs. ["Defeating Nondeterminism in LLM
Inference"](https://thinkingmachines.ai/blog/defeating-nondeterminism-in-llm-inference/) (He and others, September 2025) names the changing batch
size as the main cause, fixes the order of each reduction, and measured 26 s for the stock engine, 55 s for its first
version and 42 s with a better attention kernel. It says that servers on CPUs have the same problem and gives no
version for them. [SGLang](https://docs.sglang.io/advanced_features/deterministic_inference.html) offers this as
`--enable-deterministic-inference`, with attention backends for accelerators. Two papers avoid such kernels, because
they are slow: LLM-42 ([arXiv 2601.17768](https://arxiv.org/abs/2601.17768)) verifies tokens under a fixed schedule and rolls
back, and CoRun ([arXiv 2608.14376](https://arxiv.org/abs/2608.14376)) pads batches to a fixed shape and reports that
batch-invariant kernels cut the throughput of serving by up to 74%. Both were evaluated on GPUs.

For CPUs, llama.cpp's open [pull request 31504](https://github.com/ggml-org/llama.cpp/pull/31504) repairs the matrix products of
Q4_K, F32 and BF16 and can turn off the tiles. It leaves attention as it is. With attention and cells
repaired too, it is the `minimal` arm above. A search of papers, llama.cpp, ik_llama.cpp
and vLLM found no CPU engine with the whole property and a published cost. That does not show that there is none.

## Path upstream

1. Report the two attention paths and the split over threads, with a small reproduction. This needs no new kernel.
2. Offer the attention operator and the 16-row kernels one at a time. Each is a gain for stock without the switch.
3. The switch comes last, together with pull request 31504, whose reviewers already discuss this property.

Nothing has been posted. Every step needs the maintainer's approval.
