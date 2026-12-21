# Q4 column layout in complete SmolLM2 forward passes

The baseline at `f8649bc5` uses the existing 16-row AVX-512 VNNI
panels and tiles prompt tokens up to 16 at a time. Compare it with two
column layouts, both tiling up to eight, first with separate arithmetic
then with guarded FMA. The primary comparisons are rows / guarded in
prefill and decode separately. Also run rows / separate and separate /
guarded to isolate the effect of the guarded update. The layout comparison
includes tile and instruction selection differences. It cannot assign a
cause to each. Fewer shuffles should help prefill. Decode could regress
if weights dominate traffic and the extra scale checks cost more than
the saved multiplies.

* Single pinned physical core on z, one worker, Clang in the pinned
  shell, `-O3 -march=znver5 -mprefer-vector-width=512 -fno-fast-math
  -ffp-contract=off -fno-lto`. Same three objects, reverse their link
  order and the placement of the common indirect timer for a second
  layout. Inspect the actual code and exercise both the counted and
  ordinary model drivers before timing. Require nearest-even without
  FTZ or DAZ. Use the [weight and prompt pins](../tests/inference/replay.py).
* Each arm loads and packs its own copy of the same model once. Use
  41 tokens, a single batch, last position logits and greedy token.
  Separately start with the same serial prompt cache and first choice
  and time eight consecutive autoregressive decode steps, including
  every choice. Include attention, cache writes, scratch allocation,
  normalization, projections and greedy selection. Exclude file I/O,
  packing, initial cache restoration, checks and tokenization. These
  are steady state measurements with raw and packed weights resident
  in host memory. Record their byte counts separately. No cold-start,
  multithreaded, quality or comparison to a different engine is inferred.
* Use seed 11 for the pinned prompt, 29 for 41 synthetic tokens
  from `schedules.tokens(41, 29)` and 47 for 41 repetitions of token 33.
  Compare every logit, token and K and V word against the one-token
  row driver, including the original prefix on decode. Verify the
  canonical serial digest before deriving these controls. Restore
  only the prefix in the poisoned destination for decoding. Fail on
  any wrong byte, incomplete call or calibration above one repetition.
* Apply the [paired protocol](README.md), `CLOCK_MONOTONIC_RAW`,
  `trial.Session` with preflight, calibration and warmup, 30 paired
  blocks per seed per comparison and link order. Use the existing
  host activity and scheduler gates, reject whole sessions and log
  the cause. Use the paired median ratio and its 95% bootstrap interval
  from 10,000 block resamples per cell. Report regressions and variation
  across layouts and prompts, without pooling shared observations.
  Do not use cloud or shared-runner timing as a gate.

## Repetition with independent sessions per link order

At `faf38048` both full sessions passed the prespecified activity and
scheduler checks. An additional accounting check from the shared-offset
study rejected them. Measured duration differed from the total recorded
ticks on one **other** logical CPU by more than 80 ms. The cause is
unresolved. These differences alone do not show interference on CPU 14.

| Session | Elapsed ns | CPU | Total / busy ticks | Excluded archive SHA-256 |
|---|---:|---:|---:|---|
| 1 | 46,756,909,813 | 3 | 4667 / 12 | `e04fa2e4762c2dc4f55c96fba3ccc1d0902223254a7c3153cd9778b65bd3822f` |
| 2 | 46,757,546,655 | 4 | 4667 / 19 | `d81b363c05201870266a3d0ae29d0193abba96dceb9f5d29c1c2cb297ea0d919` |

Keep both excluded. To reduce the accounting interval, repeat with each
link order in its own process, primary then reverse. Use the same binaries,
workloads, seed order, sample counts and comparison labels. Before using
an estimate require both sessions to pass all earlier checks, plus the
same accounting check on every logical CPU and equality of all timed
binary digests to the first run. Do not retry by choosing a faster run.
Retain a failure even if a successful recording follows.
