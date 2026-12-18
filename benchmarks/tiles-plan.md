# Fixed-pitch BF16 inference study

The primary question is whether **4×3 assembly** improves single-worker
64-token prefill over forced ggml row dots at the same sequential logit
bits. Reuse the [pinned SmolLM2 and llama.cpp inputs](../docs/llama.md)
on z. Secondary questions cover the [new matrix kernels](../docs/matrix.md#fixed-pitch-and-larger-tiles),
single-token steps and the independent stock-batch contract. Only the
primary comparison is confirmatory in the statistical sense. Keep all
results, including slower candidates and unsuccessful hypotheses.

## Comparisons

These are the 36 suites in [`tiles.py`](tiles.py). A pair `X:Y` gives
the baseline and candidate [command bytes](../docs/matrix.md#batching-with-the-row-result).
Run each suite independently. The default workload is a 64-token prefix
with the final output requested. `q+s` means a prefix of `q` followed by
`s` individual decode steps, with the final logits from every call.
For `serial` copy all positions on both sides.

| Suites, in order | Pairs, in order | Question or workload |
|---|---|---|
| `repro` | 2:C | **Primary**. Original fallback vs fixed 4×3 |
| `direct`, `prior` | 7:C, 6:C | Linked row calls and the earlier 4×2 intrinsics |
| `merge`, `pitch` | 5:A, A:B | Narrow merge, then fixed pitch and new register layout |
| `shape`, `six`, `equal` | B:C, B:D, D:C | Tile shapes, including equal output counts |
| `trees42`, `trees43`, `trees62` | G:B, H:C, I:D | Separate-tree controls at the same shape and pitch |
| `short`, `tall` | L:C, M:C | One tile row per panel or all rows vs default |
| `aligned`, `overlap` | B:C, B:C | Prefixes 63 and 65; width three has 0 and 1 discarded columns |
| `odd` | 2:C | 41 tokens, including the greedy-choice witness |
| `one`, `linked`, `height` | 2:F, O:F, E:F | 1+0, original fallback, linked row calls or 8×1 vs 12×1 |
| `trees8`, `trees12` | J:E, K:F | 1+0, separate-tree controls |
| `decode`, `decode8` | 2:F, E:F | 1+7 |
| `combo`, `mix8`, `mixtree` | 2:N, U:N, V:N | 16+4, composite policies |
| `mixed`, `last` | 2:N, C:N | Composite policy and effect of the last four products |
| `serial` | S:N | 64 one-at-a-time vs one batch of 64, all logits |
| `stock46`, `stock64` | 0:P, 0:Q | Stock order, original library vs larger packed tiles |
| `batch46`, `batch64` | 8:P, 8:Q | Stock order, 4×4 packed vs larger packed tiles |
| `pack44`, `pack46`, `pack64` | 9:8, R:P, T:Q | Stock order, separate vs packed reductions |

The last seven suites use the original attention policy and single-chain
batch arithmetic for wide products. For the others require the two chains and vector
attention of single-token inference. Keep model weights, library code,
FP32-to-BF16 conversion, input IDs, and output policy identical within every
pair. Compare **all requested finite logit bytes on every command** to
a separate noninterposed binary using the appropriate execution order.
Use the same teacher-forced input for each arm; no sampling. Keep the
41-token witness and the 36-case sweep, including the independent token
and logit digests. No cross-contract timing ratio. Traces check shapes,
fallback calls and every accepted matrix output. The timed driver checks
aggregate dispatches, words, attention and absence of recomputation.
Include NaN detection on intrinsics paths, including the controls.

## Protocol

```sh
make llama-build smol-fetch
make check replay matrix-ubsan matrix-sweep bench-tiles
python3 -B benchmarks/tiles.py --cpu 11 --controller 6 --suite repro --out DIR
```

Use a clean, frozen jj parent, the Nix toolchain and the [previous
build flags](matrix-plan.md#protocol). Recheck ELF and live code for
the original and narrow tiles, 15 fixed-pitch symbols and compiled row.
The SHA-256 of the reference map in `tiles.check_inputs` (sorted Python
JSON, 21 token and 27 logit hashes) is
`033e19bb4301d4bd3579072f02134aca09fd692a69f635f4ecf4aa63dbbb665c`.
All 15 input/output pairs shared with the previous study reproduced.
The SHA-256 of the corresponding sorted JSON map from artifact paths to
file SHA-256 on z is
`1f4c60fda54fcb0566625fd74c7182387e3b355bcf87d5d7057bd88e7d81eb02`.
The executable hashes include an absolute library path. Run the
correctness gates over all three seeds and both layouts first.

Time `llama_process`, synchronization and copying logits into the
driver's buffer with `CLOCK_MONOTONIC_RAW`. Exclude library and model
load, tokenization, command I/O, clearing KV before the sequence,
scheduler reads, verification and hashing. Follow the [paired protocol
and host exclusions](README.md#host-activity) on logical CPU 11. For
each suite run both link orders, seeds 11, 29 and 47, 30 randomized
paired blocks each. One inference command per arm must meet the
500 µs calibration threshold. Save medians of elapsed time per sequence
and of paired baseline/candidate ratios with 10,000-resample 95%
percentile intervals. Keep separate seed and layout estimates.

The child samples its own `/proc/thread-self/schedstat` and checks its
CPU affinity and MXCSR controls on either side of each measurement.
Check that BF16 matrix and attention dispatch run on that thread.
Record elapsed and runnable-wait nanoseconds for all 66 commands per
comparison (two initial checks, two calibration calls, two warmups,
60 block arms). Exclude the entire suite if the wait exceeds 1% of
elapsed time within any complete
window totaling at least 0.5 s of timed execution, or over a comparison
including the last partial window. Start a fresh window after the
command crossing 0.5 s. Apply the independent parent and host checks
as well. Exclude incomplete runs, affinity or timer failures and
incorrect results. Report exclusions and repeat a failed suite from
the start in a fresh directory.

### Controller placement amendment

Both initial `repro` attempts at `f265b8110c42ec19c30057a2c1403d1422fbdf62`
were excluded. The controller, then on the inference CPU, waited runnable
for 16.51 ms in 1.586 s and 11.63 ms in 1.103 s. A separate diagnostic
with 48 commands found 24.09 ms of controller wait between issuing the
command and receiving its header when both processes shared CPU 11,
and zero when the controller ran on CPU 6.

Restart the study from scratch. Before starting each session, compute
all three reference outputs on CPU 11. Pin the controller to CPU 6
(separate L3) and launch the inference process with `taskset -c 11`.
The original activity and scheduler thresholds apply unchanged. Count
the controller as foreign load, including all hashing and pipe copies;
measure its wait separately from the inference thread's. Keep the
original pairings, randomization, gates, binaries and primary comparison.
