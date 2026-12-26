# One transformer layer with a fixed operation order

This experiment composes the project's quantized products, RMSNorm, online
attention, SwiGLU and residual additions into one synthetic decoder layer.
It then runs a 32-step greedy loop with rotary embeddings and a growing
key/value cache. The weights are generated, not trained. The
[SmolLM2 study](smol-4silicon.md) uses a real model.

The [T4 pilot](../tests/colab/evidence/t4-pilot.txt) prints an elapsed
time for the greedy loop. It has no paired control or timing protocol.
Neither workload has an archived performance comparison.

## The layer

Width 512, eight heads of width 64, 256 cached keys, feed-forward width
1,024 and vocabulary 256.

| Step | Operation | Notes |
|---|---|---|
| 1, 6 | RMSNorm | [32 lanes and a fixed tree](rmsnorm.md) |
| 2 | Activation quantization | Power-of-two block scales |
| 3, 5, 7, 8 | Linear projections | [`Q4_0 × Q8_0` blocks](quantdot.md) |
| 4 | Attention | [Power-of-two online softmax](online-softmax.md) with 16-key chunks |
| 7 | SwiGLU | A fixed degree-seven `exp2` polynomial instead of a library `exp` |
| 8 | Greedy choice | The lowest index wins a tie |

## What Lean proves

[`TransformerBlock.lean`](../AsIf/Optimizations/TransformerBlock.lean)
defines a layer over lists. Quantization, integer conversion, packing, the
activation function and the comparison are supplied functions, so the
theorems hold for any choice of them and say nothing about the ones used.

- `transformerLayer_batch_invariant` and `transformerLayer_batch_append` are
  facts about mapping one token function over a batch.
- `transformerLayer_attn_congr` replaces one attention function with
  another when they agree on the query vectors of the batch.
- `transformerLayer_pow2_online_eq_twopass` applies the online softmax
  theorem inside the layer. It assumes `NormalSafe` for the query vectors of
  the batch and passes one scalar accumulator to a supplied completion
  function.
- `e8m0_quant_scale_exact` moves a power-of-two scale across one rounded
  product under normal-range hypotheses.

[`RoPE.lean`](../AsIf/Optimizations/RoPE.lean) contains one arithmetic
result and two facts about iteration.

- `rope_fma_vs_mulsub_counterexample`: with `x0 = c = 3f800001`,
  `x1 = 3f800000` and `s = 3f800002`, separate rounding of
  `x0 * c - x1 * s` gives `00000000` and a fused form gives `28800000`.
- `autoreg_decode_add`: running `k + m` steps equals running `k` and then
  `m` from the resulting state.
- `autoreg_decode_congr`: two step functions that agree on every input
  produce the same run.

[`TransformerCompose.lean`](../AsIf/Optimizations/TransformerCompose.lean)
repeats these list and congruence facts for a stack of layers.
`stackEval_congr` assumes agreement of the layers being composed.
Replacing a layer with a constant function would still give batch
independence under `List.map`. This is why CLM-019c was withdrawn.
`stackEvalSingle` also ignores remaining layers when the cache list is
too short.

None of this proves that the C, Vulkan, Metal or CUDA programs implement the
definitions. The x86 leaves for
[RMSNorm](../AsIf/X86/RMSNorm.lean), [dot products](../AsIf/X86/QuantDot.lean)
and [rescaling](../AsIf/X86/OnlineRescale.lean) have separate byte-level
proofs.

## Checks

| Output | Hash |
|---|---|
| Hidden state, batch 1 (512 words) | `8c988058286cebd9` |
| Scores, batch 1 (256 words) | `85e17018a97439a4` |
| Hidden states, batch 16 (8,192 words) | `f1b188410e6452ba` |
| 32 generated tokens | `4050217ca0ebf835` |
| Keys after 32 steps (16,384 words) | `6e41335a2ea4611c` |
| Values after 32 steps (16,384 words) | `868c1ccd8f8dcd32` |
| Last hidden state (512 words) | `76f5bb48cd7f2ddd` |

- [The CPU layer test](../tests/kernels/llm_transformer.c) compares the first
  row at batch 1 and 16. [The loop test](../tests/kernels/llm_autoreg.c)
  compares 32 steps with 16 plus 16.
- The Vulkan [layer](../tests/kernels/vulkan_llm_transformer.c) and
  [loop](../tests/kernels/vulkan_llm_autoreg.c) drivers pin the hashes. The
  layer driver compares every row with the CPU result on
  [llvmpipe and RADV](verification-tiers.md#incomplete-vulkan-model-batches).
- [The T4 record](../tests/colab/evidence/t4-pilot.txt) contains all seven
  hashes.
- The [Metal layer](../tests/kernels/metal_transformer.m) and
  [loop](../tests/kernels/metal_autoreg.m) drivers pin the hashes. No Metal
  log is tracked.

The CPU tests also run a baseline with one-accumulator RMSNorm, dequantized
products and library `expf`. It changes 419 of the 512 hidden words of the
first row, by up to 256 ULP. It chooses the same token there, and its 32
generated tokens also match. This workload shows a difference in bits, not
in decisions.

Replay with `make llm-transformer llm-autoreg`, then
`make gpu-transformer-soft gpu-autoreg-soft` for software Vulkan or
`make gpu-transformer gpu-autoreg` on the AMD host.
