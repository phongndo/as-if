# When llama.cpp keeps the same logits across batches

[Patch](../benchmarks/llama_batch/one_order.patch) ·
[Attention](../benchmarks/llama_batch/attention.h) ·
[Weights](../benchmarks/llama_batch/weights.h) ·
[Proof](../AsIf/Optimizations/BatchOrder.lean) ·
[Tests](../tests/kernels/llama_batch.py) ·
[Plan](../benchmarks/llama-batch-plan.md) ·
[Evidence](../benchmarks/llama_batch_evidence.py)

llama.cpp computes other logits for the same text when other requests share its batch, when the
prompt arrives in other pieces, or when it runs with another number of threads. With this patch and
`GGML_CPU_ONE_ORDER=1` the [grid](../benchmarks/evidence/llama-batch-grid.json)
matched a reference shape in all 132 comparisons across six files.
There were 28 distinct shape descriptions. On Qwen3-8B and Qwen2.5-1.5B in Q4_K_M no measured request
was slower than stock with 8 threads (median of each comparison). **ik_llama.cpp is faster on long prompts**: there the patch reaches
0.73 to 0.89 of its speed. ik_llama.cpp changes its words too, and for large batches it computes with other weights.

**The patch does not yet cover every model.** After the sessions an audit and a second reading found that words still change [in six cases](#limits): matrices in `IQ4_NL`, flash attention turned off,
caches with a sliding window, models with latent attention (MLA) whose matrices are F16 or F32, embeddings pooled by the mean over texts that alternate in a batch, and images read in several calls. None of our sessions and grids has one of them.

On a CPU the reason is not a race. Different batch sizes take different kernels, and these add in
different orders. The patch gives every row one order.

**What a user may notice.** A server can answer the same request
differently under load even at temperature 0. In stock llama.cpp
the most likely token changed at 166 of 77,760 positions in our grid.
A changed token can affect the rest of the answer. The grid does
not measure response quality.

## Two claims

**1. Batch invariance on the grid.** The [speed criterion](../benchmarks/llama-batch-plan.md#decisions)
requires the 95% interval for every primary comparison against stock
to stay above 0.95 in each session. This applies to the two larger
models with eight threads. Each build used its own
reference shape for each file. The patch changed no logits between
shapes. Stock changed at least one word in 100 of 132 comparisons.
The grid spans 1 to 512 tokens per call, 1 to 16 threads, 1 to 4
sequences and two kinds of cache.
The speed was measured with 8 threads and with one. The groups with 16 threads were not completed.

**2. The kernels are faster than stock on prompts.** This gain is not a merit of the property. It comes from kernels
for 16 matrix rows, a faster attention and prefetching. Stock could take all of them and stay as it is. Without them
the property costs speed on a long prompt: 0.58 to 0.73 of stock's, the last row of the table. That row is an estimate from two
measured ratios, because both builds were timed against the patch and not against each other, and on the 1.5B model only.

Speed on the two larger models, both sessions, Ryzen 9 9950X, 8 threads:

| Against | Its words | Prompt, 40 tokens | Prompt, 512 and 2,048 | Decode |
|---|---|---:|---:|---:|
| Stock | Change | 1.74 to 1.85 | 1.82 to 2.12 | 1.00 to 1.02 |
| ik_llama.cpp | Change, and other weights for large batches | 1.83 to 1.89 | **0.73 to 0.89** | 0.97 to 0.98 |
| Stock with a micro-batch of one token | Equal for one sequence and one number of threads | | 24.48 to 24.55 (1.5B, 512) | |
| The property without new kernels, against stock | Equal | 0.93 to 0.94 | **0.58 to 0.73** | 0.99 |

These programs have options that Nix's compilers add and a release does not have. With the options of a release instead, stock's time divided by the patch's was
smaller in all four cells of an exploratory session, by 0.2% to 1.6% (`llama_batch` in [`hardening.json`](../benchmarks/evidence/hardening.json); 1.5B only, 8 threads, and each 95% interval includes no change).
So the table may show the gains slightly too large, but by less than the 3% that was set before the run as the limit for new sessions.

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

Where this does not apply, one slower path was meant to serve every batch size: attention with ALiBi, a clamp, sinks
or a head size that is no multiple of 16, and matrices of other types, of experts, or with a number of rows
that is no multiple of 16. For `IQ4_NL` that [is not so](#limits). The [header](../benchmarks/llama_batch/one_order.h) lists them. The sessions did not measure
the speed of these paths.

**Some of these files lose a fast kernel of stock.** With the switch on, stock's own repacked kernels are never chosen. On this CPU stock has them for `IQ4_NL`, `MXFP4` and
`Q2_K`, for `Q4_0` and `Q4_K` if the number of rows is a multiple of 8 and not of 16, and for matrices of experts. So a model with experts, such as gpt-oss in `MXFP4`, gives them up
with the switch.

**Prompts get slower with the switch for files of many other types, some of them several times.** That was seen in one exploratory run, which is not archived, on small files with random weights and a prompt of 512 tokens.
The slowest were `IQ4_XS`, `Q5_K` and `Q3_K`, also as matrices of experts, then `IQ4_NL` and `Q2_K`, and by less experts in `MXFP4` and `Q4_0`. For the first three and `Q2_K` stock has a kernel for tiles of rows and columns, which the switch turns off.
Answers, one token at a time, did not get slower in that run.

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

The order argument uses the same operations on both sides. `one_order`
requires two plans that cover the requested output, equal queries
and identical ordered lists of visible cells. It assumes `Lawful`,
that the maximum respects the given ranking and that equal-ranked
maxima give equal weights. It is a statement about attention.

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

Two sessions, in the time of the host (UTC−8). Session 1 ran on 2026-12-22 from 19:13 to 20:12 at revision `0e335e8e`, and for the 1.5B model with 8 threads
on 2026-12-23 from 01:03 to 01:09 at `89349e6e`. Session 2 ran at `89349e6e`, on 2026-12-23 from 01:12 to 08:07, for the 8B model only six hours after session 1, and for the 1.5B model with 8 threads
on 2026-12-24 from 00:05 to 01:08. All of them timed the same programs.

The limits for a quiet host rejected 140 tries, 94 of them rounds of the 1.5B model in session 2: other programs of this project kept waking on
siblings of the timed cores. Then these programs were bound to other cores, and the eight rounds that were still missing passed one after the other in four minutes. A rejected try shows no time, and the
[list](../benchmarks/evidence/llama-batch-rejected.json) names each one with its reason.

Did the rejections choose the better rounds? An audit found a way to ask: the length of each load window is known also for a rejected try, and with the order of the requests it gives
the speed of the two arms. [`llama_batch_rejected.py`](../benchmarks/llama_batch_rejected.py) repeats that. In the 60 of 94 tries that are long enough the patch was as fast against stock as in the
accepted rounds: median 1.002 of their ratio, range 0.985 to 1.030.

How many times as fast the patch is, both sessions,
with losses above 5% in bold:

| Model, threads | Against | p40 | p512 | p2048 | Decode |
|---|---|---:|---:|---:|---:|
| Qwen3-8B Q4_K_M, 8 | stock, **primary** | 1.74 / 1.77 | 2.12 / 2.11 | 2.09 / 2.08 | 1.00 / 1.00 |
| | ik (changes words) | 1.87 / 1.83 | **0.87 / 0.86** | **0.89 / 0.89** | 0.98 / 0.98 |
| Qwen2.5-1.5B Q4_K_M, 8 | stock, **primary** | 1.85 / 1.83 | 1.82 / 1.82 | 1.82 / 1.83 | 1.02 / 1.01 |
| | ik (changes words) | 1.83 / 1.89 | **0.73 / 0.73** | **0.77 / 0.77** | 0.97 / 0.98 |
| | minimal | 1.96 / 1.97 | 2.50 / 2.52 | 3.12 / 3.14 | 1.02 / 1.03 |
| | micro-batch 1 | | 24.55 / 24.48 | | |
| Qwen2.5-1.5B, 1 | stock | 1.99 / 1.97 | 1.96 / 1.96 | | 2.00 / 1.98 |
| SmolLM2-135M Q8_0, 8 | stock | 1.28 / 1.29 | 1.76 / 1.77 | 1.86 / 1.84 | 1.00 / 0.98 |
| SmolLM2-135M Q4_0, 8 | stock | 1.43 / 1.46 | 2.13 / 2.16 | 2.08 / 2.09 | 1.11 / 1.12 |
| SmolLM2-135M BF16, 8 | stock | 1.02 / 1.02 | 1.20 / 1.20 | 1.38 / 1.38 | 1.01 / 1.02 |
| SmolLM2-135M F16, 8 | stock | 1.03 / 1.03 | 1.15 / 1.15 | 1.33 / 1.33 | 1.03 / 1.02 |
| 16 threads: 8B, 1.5B, 135M in Q8_0 and BF16 | stock | Not completed | | | |

**The groups with 16 threads were not completed**, so there is no claim about their speed. Every core then has a worker, and each
other process of the host disturbs one. 20 tries gave no result: three of each of the four groups as a whole, and eight of the
first round of the 8B model. The host rejected 19 of them, and one ended with its hold.

**Decisions under the plan.** Against stock, the lowest 95% bound on the
two larger models comes from [8B decoding in session 2](../benchmarks/evidence/llama-batch-8b-8-2.tar.gz).
Its interval of 0.999553–1.007351 includes parity and clears the required
0.95. For 512 and 2,048 tokens the lowest bound is 1.818
([1.5B, 512 tokens, session 1](../benchmarks/evidence/llama-batch-1.5b-8-1.tar.gz)),
above the required 1.15. Only ik_llama.cpp beat the candidate by over 5%,
at 512 and 2,048 tokens on both models, as expected. The lowest median
against stock in any group was 0.98 for 135M decoding in Q8_0.

## Limits

- **Six cases that still change words**, found after the sessions. An independent audit found the first three and measured them. [`llama_batch_gaps.py`](../tests/kernels/llama_batch_gaps.py) repeats its runs with the program of the sessions,
  and `python3 -B benchmarks/llama_batch_gaps_evidence.py` checks the [record](../benchmarks/evidence/llama-batch-gaps.json). The others were seen in runs that are not archived. A second version of the patch is to close them.
  - *Matrices in `IQ4_NL`.* With the switch on, `sgemm.cpp` still takes two columns or more with one accumulator, and a single column goes to `ggml_vec_dot_iq4_nl_q8_0`, which has two. One column and seven differ in 725 of 1,024 words of a product.
    In a file with this type the logits of calls with one and with seven tokens differ from position 1 on. With the switch off the 64 positions of the record are equal, since stock then repacks these matrices for both, so here the switch takes away what stock had. That is no promise of stock: in a longer run, which is not archived, stock's words also change, from position 256 on, and with 16 tokens a call or more from the first one on. This is not rare: `llama-quantize` falls back to this type for rows whose length is no multiple of 256.
  - *Flash attention turned off.* The scores then are a matrix product whose memory layout depends on the number of tokens, and the layout chooses between tinyBLAS and `vec_dot`. Stock takes `vec_dot` for both, so here the
    patch **adds** a dependence: 2,352 of 3,072 words of such a product differ for F16 and 2,398 for F32, and none in stock. As a whole a model without flash attention changes its words in stock too, from position 0 on, with the switch from position 1 on.
  - *Caches with a sliding window*, as in Gemma and gpt-oss. The patch sorts the cells of a unified cache only. A window reuses its cells, so their order depends on the size of the micro-batch. With a window of 200 tokens, calls of 300 and of 40 tokens
    differ from the full cache (`swa_full`) from positions 512 and 256 on, and the full cache gives equal words for both. The test needs a model with a window and renames SmolLM2 to one, so its text has no sense and only the order of the sums counts.
  - *Models with latent attention (MLA)*, as DeepSeek 2, if their matrices are F16 or F32. Two products take a permuted right side, also with flash attention, so they have the gap of the second case. Seen in a small model with random weights.
  - *Embeddings pooled by the mean*, if the tokens of two texts alternate in one batch with a unified cache. The mean is a sum over all tokens of the batch, with zeros for the other text. A text whose tokens stand together kept its words in the runs.
  - *Images whose tokens share a position (M-RoPE)*, if they are read in two calls and lie in the cache in another order. Seen in a small model with random weights.
- The planted errors lie in the headers and none in the patch file. No file of the grid has a type that is tiled and not repacked, such as Q5_K. So a lost condition in `tiled.cpp` would pass the tests.
- The headers use AVX-512 without a guard. The patched tree probably does not compile for a CPU without it, even with the switch off.
- One machine, with AVX-512, VNNI and BF16. There is no version for AVX2, AMX or Arm.
- Three models of three architectures. No model with experts, whose matrices take the slower path and [lose stock's repacked kernels](#what-the-patch-does).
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
