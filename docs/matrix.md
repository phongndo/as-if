# Two arithmetic orders in CPU inference

With [the pinned SmolLM2 BF16 model, llama.cpp and CPU build](llama.md),
the highest-scoring next token changed on a 41-token prefix. Computing
all 41 positions in one batch picked **3711**. Computing the identical
token IDs one at a time picked **2049**. This is a comparison of finite
logits with no sampling. Both orders use the same FP32-to-BF16 converter.

```sh
make llama-build smol-fetch
make matrix-check matrix-ubsan matrix-sweep
```

The [driver](../benchmarks/llama.c) uses one CPU worker and clears the
context between evaluations. The [test](../benchmarks/matrix.py) checks
the unmodified executable against pass-through interposition before
comparing orders. Seed 29, final-position output only, SHA-256 of the
41 little-endian int32 token IDs:
`ec252fd4a263ce8134d3d76f2f2ddfab0a66402d2ba7f0557bc16b07b83c7d57`.

| execution | score for 3711 | score for 2049 | SHA-256 of final 49,152 binary32 logits |
|---|---:|---:|---|
| stock batch | 22.62970352 | 22.59939957 | `cebeaf78669f713472268c1a1ba51c423547144c3649fead5fa6a642cda2a989` |
| single tokens | 22.59718895 | 22.59978294 | `623a9f01581fd776173431b3726389f2e4574623f30deebb0eb89b3a1bbe8565` |
| batch with row dots | 22.59718895 | 22.59978294 | `623a9f01581fd776173431b3726389f2e4574623f30deebb0eb89b3a1bbe8565` |

Requesting logits at every position changes the dimensions of the last
matrix products. The stock 41-way output still picks 3711 at position 40,
but its final logit vector hashes to
`a35b708dbd7d455f1653d30c5789baf86c2e1b24db17150dc3fcb76aa0673842`.
Compare the same output policy when testing changes.

## Where the calculations differ

The [interposer](../benchmarks/matrix.c) has two independent switches.
Both call through to the unmodified libraries. All counters are for
intercepted calls; the driver checks the CPU dot binding and that the
counts of declined BF16 output entries and vector dots agree.

1. [llamafile_sgemm](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/ggml/src/ggml-cpu/llamafile/sgemm.cpp#L4363-L4451)
   declines single columns. In the batched BF16 path each output uses
   one chain of `VDPBF16PS` per vector lane. Declining BF16 × BF16 → F32
   forces the [row dot](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/ggml/src/ggml-cpu/vec.cpp#L137-L156).
   With these lengths it splits consecutive 32-element groups between
   two chains, reduces each separately to binary32, adds them in binary64
   starting at positive zero, then narrows. The compiled horizontal trees
   combine offsets 8, 4, 2 and 1 in that order. The intermediate roundings
   make these two programs observably different.
2. [CPU flash attention](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/ggml/src/ggml-cpu/ops.cpp#L9684-L9712)
   can switch to tiles at 64 queries. Setting `use_ref` on a local copy
   of the parameters for this operator forces the vector path. There are
   30 calls per batch. The context is too short for split-KV at 512.

For a 64-token prefill with only the final output requested, the BF16
matrix dispatch accepted 60 products of shape `(m,n,k)=(576,64,576)`,
60 of `(192,64,576)`, 58 of `(1536,64,576)` and 29 of `(576,64,1536)`.
The strides were `(k,k,m)` elements. Four single-column products used
52,800 row dots. Declining all of them instead gave 9,772,608 row dots
covering 6,655,868,928 input pairs. Four subsequent single-token steps
in the 16+4 test used 818,688 dots on either path.

## Sweep

Three seeds (11, 29, 47), each with prefixes of lengths 2, 3, 4, 5, 7,
8, 16, 32, 41, 63, 64 and 128. Request every output. Compare each batch
to a separate unmodified process evaluating each token sequentially.
Of 55,001,088 logit words across the 36 cases, 55,000,591 differed for
stock batching. Greedy choices differed at position 42 of seed 11,
length 63, and position 40 of seed 29 at lengths 41, 63, 64 and 128.
These repeated prefixes are dependent observations. No inference about
frequency in normal requests or model quality follows.

* With row dots alone all 30 cases below 64 matched every serial bit.
  All six longer cases still differed, starting at position 1. For
  seed 11, length 64, 3,096,563 of 3,145,728 words differed.
* With vector attention alone every case still differed. Below 64 this
  switch left stock batch results unchanged.
* With both switches all 36 outputs were byte-identical to serial.

The two baselines serve different objectives. Replacing the stock batch
kernel must preserve its one-chain result. Accelerating reproducible
batching must preserve the two-chain row result and the appropriate
attention order. [llama.cpp PR 31504](https://github.com/ggml-org/llama.cpp/pull/31504)
already proposes routing some batch products through single-row code.
This experiment concerns a specific CPU and BF16 model. It does not
reproduce the quantized GPU reports in [issue 25618](https://github.com/ggml-org/llama.cpp/issues/25618).
The tested `libggml-cpu.so` SHA-256 was
`94591677eff390ff46db2117e04e34dd0f7ef2da1b01630ef6d5267e8ba06667`,
`libllama.so` was
`c256a3b1ef29044e6d1cd712b10f8117d4ec70d2f638d034d9acd7bda5f535e9`.

## Batching with the row result

The [decoded 4×2 tile](x86.md#660-byte-bf16-dot-tile) computes eight
outputs in parallel. Its 16 accumulators keep the row order. A
[panel loop](../experiments/matrix/product.c) uses 16 consecutive weight
rows for `k=576` and eight for `k=1536`, traversing the batch in pairs.
When the last column is alone it computes the last two columns and stores
only the missing output. Single-column problems continue to use ggml.
The input and output strides must be `k,k,m`, `m` divisible by four and
`k` a positive multiple of 64. The experiment requires disjoint output,
one CPU worker and default MXCSR controls.

| Mode | Matrix dispatch | Attention | Comparison in the sweep |
|---|---|---|---|
| 0 | Original | Original | Noninterposed batch |
| 1 | Fallback row dots | Original | Isolate matrix order |
| 2 | Fallback row dots | Vector | Sequential |
| 3 | Original | Vector | Isolate attention order |
| 4 | 4×2 assembly | Original | Mode 1 |
| 5 | 4×2 assembly | Vector | Sequential |
| 6 | 4×2 intrinsics, separate reductions | Vector | Sequential |
| 7 | Same panel loop calling `ggml_vec_dot_bf16` | Vector | Sequential |
| 8 | 4×4 intrinsics, one chain and packed reductions | Original | Noninterposed batch |
| 9 | 4×4 intrinsics, one chain and separate reductions | Original | Noninterposed batch |
| A | [4×2 assembly, binary32 merge](x86.md#649-byte-bf16-dot-tile) | Vector | Sequential |

For the pinned CPU build, [the matrix proof](x86.md#matrix-traversal)
compares the 4×2 panel schedule with calling the original compiled row
dot at every output. It models the outer loops at source level.
[`make panel-isa`](x86.md#testing-the-compiled-traversal) checks the
compiled caller using tagged returns. The model trace recomputes each
intercepted replacement into separate storage
with the linked row dot or batched SGEMM and checks every byte before
returning to the graph. For each of modes 4–7 and A it checked 229,027,968
intermediate binary32 words over the 36 all-position cases. Modes 8–9
checked 225,957,888 each; they leave batches smaller than four to ggml.
All checks passed. Each mode 4–9 and A also matched **all 55,001,088 logit
words** of its corresponding reference, including the greedy witnesses.
The separate 41-token final-output check is excluded from those counts.
For 64 tokens and final-only output each of modes 5 and A replaced 9,719,808 dots in
1,214,976 assembly calls. The 52,800 single-column row dots remained.

Checksums for the sweep, SHA-256 of the concatenated 32-byte per-case
SHA-256 digests, in the seed and length order above:

| Data | SHA-256 |
|---|---|
| Token IDs | `461f89134501a140c906cf91a5ec7f06d34df4196f5f7c5f3818d753e599c605` |
| Stock batch | `ab187491967ed835436cd135aea3d606306bf5085ab345446dd93424df617efe` |
| Mode 1 | `0b8a1faf86b6272407654beac131f25cc2069d9da09615fe2e132d3c4fcbd3bd` |
| Sequential | `ec46eb4746bdabfc92044cf368720ab5a81022f5737edcad29ed85a25009db2b` |

The sweep enforces these four digests and both 41-token output policies.
Trace binaries also check every shape, stride, dispatch, multiplicity,
fallback dot count and input-pair count. The new timed binaries check
aggregate dispatch counts, accepted output sizes, attention decisions
and absence of recomputation after stopping the clock. Both arms incur
the counter updates. The first study below used the earlier drivers.

## Why the intrinsics paths need a fallback

On the same host, create a BF16×BF16 matrix product with `m=n=4`,
`k=64`. Fill both inputs with positive zeros except `A[0,0]=0x7fc1`
and `A[0,2]=0x7fc2`. In `C[2,0]` (column 2, row 0) the compiled
batched library returns `0x7fc20000`. The packed tree returns
`0x7fc10000`. These are different quiet NaNs. Operand order can change
inside the compiler's independent horizontal reductions, including with
`-fno-fast-math`. The row function and the assembly tile use a fixed
order in the pinned builds.

`make matrix-products matrix-ubsan` runs the [guard and graph tests](../tests/kernels/product.c).
The expanded corpus covers 38,640 synthetic products and 4,546,080
output words per build. It includes guard-page ends, offsets 2, 62 and 4
bytes from alignment for A, B and C respectively, and aliased read-only
inputs. The packed paths matched their respective fixed-order oracles.
The separate-tree 4×2 and 4×4 controls changed 138,218 and 39,992 quiet
NaN words respectively. With UBSan those counts became 138,218 and zero.
Against the actual ggml graph the unguarded packed 4×4 changed 15,210
of 106,848 words, all quiet NaNs. These adversarial inputs contain
deliberately dense NaNs. The counts depend on code generation.

To probe reduction order independently, place the products `2²⁴`, `1`
and `−2²⁴` in three different lanes of either group of 32. Only adding
the first two together first loses the unit. For the `8,4,2,1` tree the
first pair shares the longest suffix of low index bits. All six paths
matched the predicted 2,240 zeros and 4,480 ones over the 6,720 ordered
triples in each of 16 output positions.

Modes 6, 8 and 9 now test every output vector with `VFPCLASSPS`. If
any result is NaN, the original operation recomputes the entire matrix.
Each of these modes recomputed 234 of 468 graph products. Modes 4, 5,
7 and A accepted all 468. The guard build replaces provisional words
with signaling NaNs just before fallback to expose incomplete rewrites.
Modes 4–9 and A then matched all 106,848 graph outputs each. No
recomputation was needed on the model sweep. Both 4×2 assembly variants
have decoded tile proofs. The compiled C panel loops, interposition and graph
tests provide experimental evidence. Sticky status flags are outside the
graph comparison. See the [timing plan](../benchmarks/matrix-plan.md).

## Whole-model timing

On one core of the Ryzen 9 9950X the decoded tile more than doubled
prefill throughput relative to two ways of calling the same ggml row
dot. **The choice of baseline matters.** Most of the gain was available
to a C intrinsics implementation keeping eight output dots in flight.
That implementation was faster than the assembly even with its NaN
check. Stock batched inference was faster still, with different logits.

The [measurements](../benchmarks/README.md#first-cpu-study) used
`7e8bcbff6d511a3b3872ec98dbdbb2da2292bf7c`. Time in ms covers processing
the token IDs, synchronization and copying logits. It excludes model load,
tokenization, clearing the KV cache, transport and verification. Use the
last output of each batch except for `serial`, which copies all 64
positions. All requested bytes matched the corresponding unmodified
reference process on every run. Ranges span the three seeds and two
link orders, or three seeds in one layout for `serial`. Each ratio
comes from 30 randomly ordered pairs.

### Match single-token evaluation

| [Suite](../benchmarks/matrix-plan.md) | Baseline | Baseline ms | 4×2 ms | Paired speedup |
|---|---|---:|---:|---:|
| [repro](../benchmarks/evidence/matrix-repro.tar.gz), 64 | ggml fallback | 124.65–128.98 | 53.36–54.15 | **2.301–2.383×** |
| [direct](../benchmarks/evidence/matrix-direct.tar.gz), 64 | same panels, linked dots | 111.48–112.93 | 53.00–54.48 | 2.060–2.113× |
| [trees](../benchmarks/evidence/matrix-trees.tar.gz), 64 | intrinsics, separate trees | 52.13–52.72 | 53.18–54.38 | **0.969–0.982×** |
| [odd](../benchmarks/evidence/matrix-odd.tar.gz), 41 | ggml fallback | 80.40–82.84 | 35.00–35.76 | 2.270–2.337× |
| [decode](../benchmarks/evidence/matrix-decode.tar.gz), 16+4 | ggml fallback | 58.40–59.51 | 41.26–42.10 | 1.412–1.431× |
| [serial](../benchmarks/evidence/matrix-serial.tar.gz), all 64 | 64 individual evaluations | 401.11–402.60 | 65.87–66.25 | 6.073–6.107× |

For the primary comparison the paired medians and individual 95%
bootstrap intervals were:

| Seed | First layout | Reversed layout |
|---|---:|---:|
| 11 | 2.335 [2.332, 2.341] | 2.383 [2.381, 2.391] |
| 29 | 2.345 [2.340, 2.348] | 2.328 [2.326, 2.330] |
| 47 | 2.355 [2.352, 2.358] | 2.301 [2.298, 2.302] |

The serial comparison also changes batching and reuse of weights. The
16+4 trial changes only prefill; all four single-token steps keep the
original matrix path. An initial 16+4 session was discarded for activity
on another CPU (81% in one window). The 41-token run reproduced the
seed-29 single-token decision above.

### Match stock batching

Here the candidate is the one-chain 4×4 intrinsics path with fallback,
mode 8. Both arms keep the default attention policy. These tests use 64
tokens and request only the last position.

| Suite | Baseline | Baseline ms | 4×4 ms | Paired speedup |
|---|---|---:|---:|---:|
| [stock](../benchmarks/evidence/matrix-stock.tar.gz) | Original batched SGEMM | 46.15–46.44 | 38.92–39.49 | **1.176–1.186×** |
| [batch](../benchmarks/evidence/matrix-batch.tar.gz) | Same panel loop, separate trees | 40.36–40.68 | 38.69–38.98 | 1.041–1.046× |

The packed reductions helped in this one-chain control. The two-chain
result went the other way. Changing instruction selection, scheduling
and calls together prevents attribution to shuffle counts alone.
For scale, `llvm-nm -S build/product.o` gives 1,470 bytes for
`packed_batch`, 1,924 for `plain_batch`, 1,634 for `plain_rows`, and
2,511 for their shared `traverse`. The 660-byte assembly is separate.
These results cover this BF16 model, batch policy and CPU build.
