# Reproducible SmolLM2 inference on one to eight cores

Four workers processed a 64-token prefix in **14.17–14.23 ms** with
the fixed assembly tiles, versus **35.07–35.44 ms** forcing ggml's
single-row dots. The [primary comparison](../benchmarks/team-plan.md)
returned only the final logit row. Both paths produced the same bits
as a single worker taking one token at a time, including every byte
of the serialized sequence state. With the same tiling and separate
compiler reductions the advantage was smaller: **1.08×**. Eight
single-token calls were **slower** with the tiles.

These results apply to [one pinned BF16 model, build and pool](team.md)
on a Ryzen 9 9950X. Stock batched arithmetic [can change the greedy
choice](matrix.md) and [the saved state](retained.md). It is outside
this timing comparison. The [individual measurements](team-data.md)
give every seed and link layout, 95% paired bootstrap interval, token
rate and commitment count.

## What the matrix change buys

Each line spans six separately computed medians: three input seeds
and two link layouts. The candidate is `plain` (fixed assembly with
vector attention). Time is milliseconds per prefix plus any continuation.
Ratios are medians of paired baseline/candidate times, so values above
one favor the candidate. The ranges show variation across comparisons.

| Suite | Workers | Baseline | Baseline ms | Candidate ms | Speedup |
|---|---:|---|---:|---:|---:|
| `repro` | 4 | `rows` | 35.07–35.44 | 14.17–14.23 | 2.4658–2.4928× |
| `direct` | 4 | `linked` | 34.61–34.91 | 14.23–14.44 | 2.4120–2.4527× |
| `compiler` | 4 | `separate` | 15.36–15.43 | 14.18–14.29 | 1.0801–1.0849× |
| `one` | 1 | `rows` | 126.26–128.80 | 45.12–45.61 | 2.7878–2.8412× |
| `two` | 2 | `rows` | 65.88–66.46 | 24.59–24.71 | 2.6742–2.6912× |
| `eight` | 8 | `rows` | 19.99–20.25 | 9.18–9.23 | 2.1727–2.1987× |
| `direct8` | 8 | `linked` | 19.02–19.18 | 9.20–9.23 | 2.0641–2.0852× |
| `compiler8` | 8 | `separate` | 9.67–9.76 | 9.17–9.22 | 1.0525–1.0606× |
| `odd` | 4 | `rows` | 23.24–23.32 | 9.74–9.88 | 2.3582–2.3865× |
| `mixed` | 4 | `rows` | 29.80–29.96 | 27.25–27.31 | 1.0912–1.0967× |
| `decode` | 4 | `rows` | 37.75–37.93 | 41.12–41.22 | 0.9163–0.9200× |
| `decode8` | 8 | `rows` | 38.78–38.87 | 41.70–41.73 | 0.9286–0.9326× |
| `serial` | 4 | `serial` | 301.75–302.05 | 16.93–17.11 | 17.6236–17.7966× |

The first eight suites use the same 64-token, final-only workload.
`rows` leaves scheduling to ggml. `linked` uses the candidate's partition
and calls the library row symbol directly. The gain over 2× survives this
change at both four and eight workers. `separate` shares the shapes,
panel traversal and partition with the assembly. It has a NaN check;
no recomputation fired. This control narrows the incremental advantage
of the assembly to 5–9%. The study does not isolate individual instructions.

`odd` uses a 41-token prefix. `mixed` combines a 16-token prefix with
four one-token calls. `decode` and `decode8` each process eight tokens
one by one. Width one cannot reuse weights across positions. The
measurements show a cost for using this 8×1 tile and traversal together
on multiple cores; the study does not identify the cause of that cost.
The last line requests all 64 rows. Its much larger gain combines
batching with changing the matrix code: the baseline takes 64 calls,
the candidate one.

## What adaptive proposals buy

The candidate `adjust` uses the same assembly target and a history
lookup with up to eleven guesses after the known next ID. `plain`
generates one ID per call. Each cell spans the two layouts for one
[fixed prompt](../benchmarks/greedy_inputs.py). The measured request
includes cache clearing, tokenization, prefix, generation, rollback and
detokenization. The [appendix](team-data.md) also reports generation alone.

| Suite | Workers | Baseline | Input 11 | Input 29 | Input 47 |
|---|---:|---|---:|---:|---:|
| `edit` | 4 | `plain` | 2.2446–2.2469× | 4.7586–4.7652× | 1.8296–1.8297× |
| `question` | 4 | `plain` | 0.9978–0.9979× | 1.2604–1.2606× | 0.9919–0.9919× |
| `code` | 4 | `plain` | 1.2054–1.2074× | 3.8392–3.8432× | 1.2706–1.2707× |
| `pattern` | 4 | `plain` | 7.0431–7.0482× | 6.3095–6.3224× | 6.6690–6.6848× |
| `short` | 4 | `short` | 1.1377–1.1382× | 1.1800–1.1852× | 1.0361–1.0381× |
| `forced` | 4 | `forced` | 1.2106–1.2116× | 1.7360–1.7375× | 1.1825–1.1843× |
| `trees` | 4 | `tree` | 1.0129–1.0138× | 1.0338–1.0340× | 1.0100–1.0103× |
| `edit8` | 8 | `plain` | 2.3228–2.3255× | 5.5152–5.5192× | 1.8821–1.8833× |
| `question8` | 8 | `plain` | 0.9969–0.9972× | 1.2639–1.2648× | 0.9903–0.9906× |

**All three edits were wrong.** The model kept `total`, `Friday` and
`London`. The largest edit improvement came from reproducing the same
notice unchanged: 41 committed IDs including the terminal ID, five
calls, 36 of 43 guesses accepted. At four workers this took 48.9–49.0 ms
versus 232.9–233.3 ms. Code 29 copied a signature and docstring without
implementing the function. The three deliberately repetitive patterns
accepted all 58 guesses. Questions 11 and 47 accepted 1/20 and 0/4,
respectively. Both requests slowed down in both layouts at both worker
counts. Agreement preserves those outcomes; it says nothing about
performance on correct edits or a representative prompt distribution.

The controls `short`, `forced` and `trees` use the three edit inputs.
`short` uses the upstream two-token history lookup with at most five
guesses, in our verifier. `forced` and `tree` keep adaptive proposals and
change only the matrix path to forced rows or compiler reductions.
With the latter control, assembly saved only about 1–3% of request time.
All generation comparisons used the same target policy within each arm
for prefill and continuation. In particular `plain` includes the width-one
regression above; its ratios here do not compare against the fastest
possible single-token dispatch.

## Reproduction

All 22 suites completed on the first attempt at clean revision
`d8b8ea0a3a95489e793701a48270d5ea85a6850d`, 2026-12-19 00:45–01:06 UTC.
The [plan](../benchmarks/team-plan.md) gives exact commands, executable
and fixture digests, CPU placement, clock boundaries and exclusions.
Linux 6.18.67, microcode `0xb404035`, `amd-pstate-epp`, `performance`,
Clang 23.1.5, a persistent ggml pool on physical cores in one L3 group,
controller on CPU 6. Each comparison used 30 randomized pairs. Intervals
resample those pairs 10,000 times independently per comparison.

In 1,661 host windows, maxima were 1.132 foreign cores, 18.04% on an
individual foreign CPU, 7.15% on a worker's SMT sibling and 0.566%
controller runnable wait (rounded up). Across 7,498 complete worker
windows, the largest runnable wait was 0.183%; the largest whole-comparison
worker wait was 0.029%. These counters leave blocked time and frequency
variation unmeasured.

```sh
make bench-test evidence
python3 -B benchmarks/team_evidence.py --verify docs/team-data.md
```

The [reader](../benchmarks/team_evidence.py) checks the exact archive
set, every paired time and output digest, randomized order, worker
observations, phase clocks, proposals including rejected suffixes,
and the complete appendix. The archives contain the original data
for 132 comparisons, 3,960 paired blocks, 8,712 commands, 42,372 worker
records, 3,564 phase records and 33 distinct trajectories. Replay
checks saved observations. Repeating the computations with fresh
model outputs requires the [live tests](team.md#correctness-observations).
