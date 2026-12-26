# SmolLM2-135M: one prompt, several backends

This study asks whether separate implementations of one quantized model
return the same bits for one greedy continuation. It covers one model, one
41-token prompt and 24 generated tokens.

No paired timing against llama.cpp is archived for this 24-token
continuation (CLM-019d). The [column experiment](q4-columns.md)
uses the same Q4_0 weights and compares two paths in this project.
The elapsed time in the T4 log has no matched control.

## Workload

- SmolLM2-135M-Instruct, GGUF `Q4_0`, SHA-256
  `dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307`,
  prepared by [`tools/prepare-smol.sh`](../tools/prepare-smol.sh).
- 30 layers, width 576, feed-forward width 1,536, nine query heads, three
  key/value heads of width 64, vocabulary 49,152.
- Prompt: "In mathematics, a prime number is a natural number greater than 1
  that has no positive divisors other than 1 and itself. A natural number
  greater than 1 that is not prime is called a"
- Continuation: " composite number.\n\nIn the case of a prime number, the
  only possible values are 2, 3,"

The runtimes use as-if's own activation quantization. A comparison with
llama.cpp needs the activation scales fixed first, because the two use
different ones. The [llama.cpp timing study](../benchmarks/smol-plan.md)
measures a different file and a different question.

## What was compared

The four original 64-bit FNV-1a hashes cover the 24 token IDs, the last
row of 49,152 scores and the key and value caches of 374,400 words each.
Each cache reserves 65 positions and fills 64, so the two caches
contain a total of 11,520 padding zeros. These hashes miss **23 score rows**. The
[full trace](../tests/inference/replay.py) includes all 1,179,648 scores,
for 1,928,472 words in total. CLM-019a uses this larger comparison.

| Buffer | Hash |
|---|---|
| tokens | `e15766f19965d16c` |
| last scores | `b223fa284b4b0fff` |
| keys | `8f4eefb3a9d1e2d8` |
| values | `3b92702d7be0bdad` |

| Backend | Evidence |
|---|---|
| Ryzen 9 9950X, AVX-512 VNNI | [The CPU test](../tests/kernels/llm_smol.c) fails unless sequential prefill, 41-token batched prefill and an eight-thread run agree word for word. |
| Radeon iGPU, RADV | [All 1,928,472 words](../VERIFICATION.md#compare-cpu-and-vulkan-bytes-on-the-amd-host) of tokens, 24 score rows and caches equal the CPU trace. [The driver](../tests/kernels/vulkan_llm_smol.c) also pins the four hashes. |
| Tesla T4, CUDA | [The recorded run](../tests/colab/evidence/t4-projection.txt) reports zero serial versus batched differences in tokens, all 1,179,648 scores and both caches. The serial and batched files have the same SHA-256 as the CPU and RADV trace. The tracked log retains their digests. |
| Apple M5 Pro, CPU and Metal | [The Metal driver](../tests/kernels/metal_llm_smol.m) pins the four hashes. No run log is tracked. |
| TPU v5e, JAX | The only report is private and omits the earlier score rows. See [its limits](accelerators.md#what-is-in-the-local-archive). |

A change to an earlier row can leave every original hash unchanged.
The [negative controls](verification-tiers.md) and [historical
failures](inference-audit.md) explain why the repaired host checks are
necessary. Running those checks alone does not execute a GPU. A match
is evidence for this workload and these builds. The Lean results
cover individual operations and abstract compositions of them. They do not
cover the C, Vulkan, Metal, CUDA or JAX programs. See
[the transformer notes](transformer.md#what-lean-proves).

## The same shapes with cuBLAS

The recorded T4 run also multiplies single-precision matrices of the model's
projection shapes with cuBLAS SGEMM and compares the first row at batch 1
and batch 41.

| Shape | Words that differ | Largest absolute difference |
|---|---:|---:|
| 576 × 576 | 482 / 576 | 4.768e-06 |
| 1536 × 576 | 1,395 / 1,536 | 1.550e-05 |
| 576 × 1536 | 504 / 576 | 9.537e-06 |

This is a floating-point product, so it does different arithmetic from the
quantized kernel above. It shows that batch size can change SGEMM output on
these shapes. It does not measure an effect on the model's tokens.

## Reciprocal square root on Metal

On the M5 Pro, `1.0f / sqrt(x)` compiled with `MTLMathModeSafe` did not
always equal a rounded square root followed by a rounded division, and a
one-ULP difference in one normalization changed a later generated token.
[The shader](../kernels/metal/asif_transformer.metal) therefore writes
`precise::divide(1.0f, precise::sqrt(x))`. Neither the sweep nor the
diverging run was archived, so no counts are given.

## Replay

`make llm-smol gpu-smol` runs the CPU and Vulkan tests and needs the weights
from [the optional reproduction](../VERIFICATION.md#optional-model-reproduction).
Use `make inference-vulkan` on RADV for a fresh
[word comparison](../tests/inference/replay.py) of both padded caches,
every score row and the token IDs. `make smol-trace-controls smol-cuda-controls`
challenges the host readers with damaged traces without executing CUDA.
The [T4 notes](accelerators.md#physical-t4-pilot) and
[the inference audit](inference-audit.md) give the CUDA and JAX procedures.
