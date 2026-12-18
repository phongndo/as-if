# BF16 matrix experiments in SmolLM2

Freeze these comparisons before timing. The question is whether a
[4×2 tile](../docs/x86.md#660-byte-bf16-dot-tile) can make batching
faster while reproducing the logits from individual-token evaluation.
The second question is whether the same reduction packing can improve
stock batched execution, which uses a [different accumulation order](../docs/matrix.md).

## Comparisons

Use the unmodified [pinned libraries, model and settings](../docs/llama.md)
on z. The same executable runs both arms of a comparison and intercepts
only matrix dispatch and CPU flash attention. All modes keep the stock
BF16 converter. One CPU worker. Use masked FP exceptions, nearest-even,
DAZ and FTZ off. The observables are the token IDs and all requested
binary32 logit bits. Require finite logits.

| Suite | Baseline | Candidate | Prefill + decode |
|---|---|---|---|
| `repro` (primary) | 2, ggml fallback row dots | 5, decoded 4×2 assembly | 64+0 |
| `direct` | 7, linked ggml dots in the same panel loop | 5 | 64+0 |
| `trees` | 6, intrinsics 4×2 with separate reductions | 5 | 64+0 |
| `odd` | 2 | 5 | 41+0 |
| `decode` | 2 | 5 | 16+4 |
| `serial` | S, process each token separately | 5 | 64+0, all positions |
| `stock` | 0, original SGEMM | 8, one-chain packed 4×4 | 64+0 |
| `batch` | 9, one-chain 4×4 with separate reductions | 8 | 64+0 |

Modes 2 and 5–7 force vector attention and preserve both accumulator
chains. For S the native library selects this order on its own. For
0, 8 and 9 keep the native attention decision. For each seed check
every measured result against a separate noninterposed process: serial
evaluation for the first six suites, batched for the last two. For
`serial` copy all positions in both arms. Otherwise copy the final
position of each batch. Time the complete `llama_process`, synchronization
and logit copies. As in [the converter plan](smol-plan.md), exclude
model load, input preparation, KV clear, pipe I/O, verification and hashes.
Do no sampling. Report time per sequence. Preserve the 41-token seed-29
witness. Compare identical bytes within a pair. Never combine observations
across different logit contracts.

The single-column products, including decode, fall back to ggml in
every mode. A short last group overlaps an earlier group, with only the
missing outputs stored. Non-assembly intrinsics paths test provisional
results for NaNs and fall back to the corresponding original operation.
Include this cost. Trace builds check each replaced matrix against the
linked original and count dispatches; omit tracing from the timed build.
The separate-reduction controls allow LLVM's standard optimizations,
including partial SLP. The two-chain comparison also changes instruction
selection and scheduling. No assignment of the entire gain to shuffles.

## Protocol

```sh
make llama-build smol-fetch
make bench-matrix
python3 -B benchmarks/matrix.py --sweep
python3 -B benchmarks/matrix_time.py --suite repro --cpu 11 --out DIR
```

Run the last command independently per suite, with a new output directory.
Follow the [paired protocol and activity exclusions](README.md), 30
randomized-order blocks for each of seeds 11, 29 and 47. Warm both
arms and retain paired median speedups, 95% block bootstrap intervals
(10,000 draws), elapsed times, code sizes, binary and input digests and
all observations. Exclude the whole suite on activity, affinity, timer,
binding or output failure. Retain failures and regressions.

Compile the [driver](llama.c), [interposer](matrix.c) and [product
controls](../experiments/matrix/product.c) using `ROW_CC` at
`-O3 -march=native -fno-fast-math -ffp-contract=off -fno-lto`. Use
two link orders around the same shared libraries (`matrix-time`,
`matrix-alt`), except the single all-position build `matrix-full`.
Verify the 660 mapped assembly bytes in all layouts. Relinking changes
wrapper and candidate placement. The original shared libraries stay
fixed. Each session requires a clean, recorded parent revision.
