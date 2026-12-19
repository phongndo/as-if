# Reproducible inference on one CPU cluster

**Primary comparison:** `repro`, four workers, 64 input tokens, return
only the last logit row. Measure the time to process this prefix with
forced ggml rows and with the fixed-pitch assembly. Require both arms
to reproduce single-worker, token-at-a-time scores and serialized state.
Report separate medians and 95% paired intervals for each seed and link
layout. The other comparisons test attribution and generalization.

## Workloads and baselines

Use [the same weights and runtime](../docs/llama.md) as the single-core
studies. One resident SmolLM2, one sequence, context 256, FP16 KV,
`n_batch = n_ubatch = 128`, CPU only. Link the same driver two ways
(`team`, `team-alt`). Compare the arms in the **same** process on one
persistent ggml pool per seed and layout. Keep the CPU count, masks,
activation conversion and attention policy fixed within each pair.
`serial` processes one token at a time with the library's ordinary
one-query attention. The other arms explicitly select vector attention.
The independent reference executables have no matrix interposition.

* `rows` declines the batched BF16 kernel and lets ggml schedule its
  usual row dots. `linked` partitions the output exactly as the candidate
  does and calls the linked `ggml_vec_dot_bf16` once per cell.
* `plain` uses the [verified tiles](../docs/x86.md#shared-output-with-multiple-workers):
  8×1 at width one, 4×2 at two and 4×3 otherwise. `separate` uses the
  same shapes and traversal with compiler intrinsics, separate reductions
  and a check for NaNs. The compiler variant must never need to recompute
  in the timed runs. Both controls use the same full reduction dimension
  per result as the assembly.
* On [the 12 greedy inputs](greedy_inputs.py), `plain` generates a token
  at a time. `adjust` uses adaptive lookup, at most 11 guesses per round.
  `short` uses the pinned `ngram-simple` control with a two-token match
  and up to five guesses. `forced` and `tree` keep the `adjust` proposal
  algorithm and substitute `rows` and `separate` respectively.

Run the following [22 suites](team_time.py) in order. A teacher workload
`p+s` consists of a prefix of length `p` and `s` single-ID calls.
Copy the last row of each call except in `serial`, which returns **all**
64 positions on both sides. Use the [existing token source](llama.c)
with seeds 11, 29 and 47. For generation the same numbers index distinct
prompts in each group. They also randomize the order within pairs.

| Suites | Workers respectively | Workload | Baseline → candidate |
|---|---|---|---|
| `repro` | 4 | 64+0 | `rows` → `plain` |
| `direct`, `compiler` | 4, 4 | 64+0 | `linked`, `separate` → `plain` |
| `one`, `two`, `eight` | 1, 2, 8 | 64+0 | `rows` → `plain` |
| `direct8`, `compiler8` | 8, 8 | 64+0 | `linked`, `separate` → `plain` |
| `odd`, `mixed` | 4, 4 | 41+0, 16+4 | `rows` → `plain` |
| `decode`, `decode8` | 4, 8 | 1+7 | `rows` → `plain` |
| `serial` | 4 | 64+0, all rows | `serial` → `plain` |
| `edit`, `question`, `code`, `pattern` | 4 each | corresponding prompts | `plain` → `adjust` |
| `short`, `forced`, `trees` | 4 each | edit prompts | `short`, `forced`, `tree` → `adjust` |
| `edit8`, `question8` | 8, 8 | edit, question | `plain` → `adjust` |

Stock batched inference gives different scores and state on the control
cases. Exclude it from speed ratios at this contract. The edit prompts
are the same ones on which the model previously missed all three edits.
Repetition is intentional in `pattern`. Keep all inputs, including any
regressions. Do not infer application quality from agreement on tokens.

## Observations and clocks

* **Teacher forcing.** The input hash covers three little-endian 32-bit
  words (all-rows flag, prefix length, step count) and the supplied token
  IDs, also 32-bit. The output hash covers every requested 49,152-word
  binary32 row followed by the exact `752 + 23052·(p+s)` serialized
  bytes. [Build the references](team_check.py) with `smol-all` and
  `retained-plain`; take the matching prefix of each of the 60 KV tensors.
  Check the score hashes against the five corresponding [single-worker
  suites](tiles-plan.md). Time input batch construction, model evaluation,
  dispatch checks, synchronization, position and row checks and output
  score copies. Start after clearing the previous cache.
* **Generation.** Follow the [original protocol](greedy-plan.md) for
  prompts, limits, greedy decisions, stopping, output bytes and phase
  boundaries. The primary clock for these secondary suites is the whole
  request from clearing memory through detokenization. Also record the
  generation interval starting with the first decision. Check proposals,
  including discarded IDs, separately against a reconstructed schedule.
  Compare the complete response to a fresh `greedy-plain` reference
  and its [frozen hashes](greedy-reference.jsonl).
* Use `CLOCK_MONOTONIC_RAW` around the native work. Exclude model and
  context creation, command I/O, scheduler sampling, finite-value scans,
  final state serialization, hashing and analysis. Keep the same pool for
  both batch and single-query calls. Check each worker's identity, affinity,
  MXCSR controls, matrix shapes and attention dispatches. Reject a wrong
  output on any command. Keep both SHA-256 digests for every timed pair.

## Placement, sampling and exclusions

On z, use physical cores in a single L3 group. Primary logical CPU 15;
for `w` workers, secondary CPUs `16−w` through 14 inclusive. Verify the
single-CPU affinity of each thread. The siblings are 16 higher. Use the
existing `performance` governor and `amd-pstate-epp`. Pin the controller
to CPU 6 on the other L3 and count its CPU time against the host budget.
Run on a quiet machine, serially, with a clean jj parent.

Follow the [paired protocol](README.md#host-activity). One check, one
calibration (≥500 µs) and one warmup per arm, then 30 randomized pairs.
Save 66 observations per comparison. Report median milliseconds and the
median paired baseline/candidate ratio with 10,000 paired bootstrap
resamples. Reconstruct the generation pairs in the same order. Do not
pool layouts, seeds or worker counts. Each interval is per comparison.

Sample all logical CPUs at intervals of at least 0.5 s between commands.
Exclude only the active worker set from foreign CPU accounting. Divide
by total ticks on the primary and keep the same absolute limits as for
one worker: reject a window above 1.25 foreign cores, 70% on any foreign
CPU or 10% on **any** worker sibling. Reject a session above 0.5 foreign
core or 5% on any sibling overall. Apply the controller runnable-wait
limit of 1% per window and overall. Record each worker's `/proc` task
`schedstat` run and runnable-wait deltas around every command. Apply the
same 1% wait limit **separately to each worker**, for every fresh window
of commands totaling at least 0.5 s of timed execution and the whole
comparison including any remaining partial window. These counters do
not measure all noise or time blocked at barriers.

Exclude the whole suite on any violation, clock or placement failure,
changed build, incomplete run or wrong answer. Record the reason and
restart that suite in a fresh directory. No time-based outlier removal.

## Preflight and replay

Use the pinned Nix shell, Clang 23.1.5, `-O3 -march=native -fno-fast-math
-ffp-contract=off -fno-lto`, pthreads and the [library build](llama.mk)
with BLAS and OpenMP disabled. Run the [team gates](team.mk) first.
The digests below are SHA-256 of Python `json.dumps(..., sort_keys=True)`
with default separators.

| Object | Digest |
|---|---|
| Teacher definitions, modes, arms, limit, seeds and ordered suites | `f459d14b7c2e0ab73cc54edb496126e665c619bcf2b11bdc5fdf52599b797b0d` |
| [15 teacher reference records](team-reference.json) | `0459fccafe67ef9eb669bac533990010799e0a444b2af3b08ea794ceec379076` |
| 12 greedy references | `bcb353b80d83830b884ed0137311e8dfe99190f798d88746930c0df73d063d92` |
| Paths to SHA-256 for five programs, four objects and four shared libraries | `fa1eb0ae514a6c5ec01a28b1cca09142be19631d429a2855047746b793d53639` |

```sh
make llama-build smol-fetch
make check replay fixed-library team-isa team-native team-sanitize
make team-check team-asan bench-team
python3 -B benchmarks/team_time.py --reference build/team-new.json
cmp build/team-new.json benchmarks/team-reference.json
python3 -B benchmarks/team_time.py --cpu 15 --out .local/results/team-repro-1 --suite repro
```

Use fresh destinations. Substitute each remaining suite in both places
and increment the attempt number after an exclusion. The frozen ELF
hashes include the library search path. `--check` reports the local
digest; timing requires an exact match.
