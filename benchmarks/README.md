# Measuring a speedup

Write down the workload, correctness checks, compiler options, planned sample
count, exclusions and primary metric before timing. Save this plan as a jj
revision. Report exploratory runs separately. `make exhaustive` is a correctness
test; timing that loop does not estimate the performance of an encoder.

**Tensor rows.** Start with [the BF16 contract and ggml pin](../docs/bf16.md).
Record the actual scalar, vector, tail and dispatch paths. Separate
bit-exact comparisons from comparisons with relaxed subnormal behavior.
Benchmark packed rows, recording ns/element and effective GB/s (six bytes
per element for a contiguous FP32 read and BF16 write). Cover short,
cache-resident and streaming sizes, odd lengths and misaligned vector
starts. Include a witness at the vector/tail boundary. Count model-path
calls and time full workloads with the same weights and input tokens.
Record traffic eliminated by fusion, separating measured counters from
estimates. Report a negative result if the path is cold or absent.

**GPU.** Measure kernel time with device timestamps after warmup, and
separately measure launch, synchronization, transfer and total latency.
Record device, driver, dispatch dimensions, queue, buffer residency and
workgroup size. Match formats and transfer sizes. The current Vulkan
smoke test expands outputs to 32 bits and uses host-coherent buffers;
it is unsuitable for throughput comparisons with packed device kernels.
The [RADV correctness study](../docs/gpu.md#exhaustive-hardware-result)
retains a compact export projection and hashes for both exhaustive runs.
`make evidence` checks the record without a driver. `make gpu-evidence`
also regenerates the exhaustive streams and compiled proof.

**Image workload.** Use the pinned ImageMagick revision in
[the evidence guide](../docs/evidence.md), Q16 HDRI, single-threaded. Start
with in-memory RGB8 encoding. Include a matched RGB16 control, a decode plus
encode measurement and an additional unseen image. Specify input hashes,
dimensions, color depth, enabled delegates, allocator, target CPU, compiler
flags and exactly which stages are timed. Measure how many replacements
actually execute in a separate instrumented build.

**Pair the trials.** Compare stock and candidate built from the same sources,
flags and toolchain. Check every byte before timing. Pin a physical core,
warm up, alternate order randomly within each paired block, save the seed,
and pause other heavy jobs. Aim for ≥30 independent blocks per configuration
and three seeds. Count a block once regardless of how many loop iterations
it contains. For short jobs, batch enough iterations to dominate timer noise.
Repeat with matched layout or relinking controls; record text size and the
runtime of the optimization pass. Keep regressions and the raw timings.

Starting after `c1695b51`, the [session driver](trial.py) poisons every
output byte before each call, including calibration, warmup and timed
blocks. Preparation, checking and hashing are outside the reported time.
This touches the destination before both arms and can change cache
residency relative to earlier studies. A complete write per call
cannot establish the repetition count inside a call. Use separate
translation units without LTO and check the loop in the linked timer.
For a child-process timer, also validate the child's actual work.
See the [omitted-work controls](../docs/verification-tiers.md#missing-measurements-and-reader-executions).

**Analyze.** Supply one CSV per workload, layout, seed and machine. Include
one row per block, with columns `block,baseline_ns,candidate_ns,baseline_hash,candidate_hash`.
Use actual SHA-256 output digests. Store order, input ID and other metadata
in additional columns or a sidecar. Run:

```sh
python3 benchmarks/pairs.py .local/results/rgb8.csv
```

The script rejects repeated block IDs, unequal hashes and nonpositive or
non-finite times. It reports median paired `baseline_ns / candidate_ns`
and a deterministic percentile interval from 10,000 block resamples.
The interval assumes independent blocks and says nothing about other CPUs.
Report elapsed times and speed ratios separately for each configuration.
Keep the input manifest, small raw CSVs, commands and result summary in
the reviewable evidence. Keep binaries and large datasets out of Git.

## Host activity

Before confirmatory runs, inspect host activity and postpone timing
during builds or other heavy computations. The Linux harness records
per-CPU `/proc/stat` ticks excluding guest double counting, idle and
I/O wait from busy time. Each half second or longer, between blocks,
reject a session if another logical CPU used over 70% of one core, the
SMT sibling used over 10%, or combined off-CPU activity exceeded 1.25
cores. Also reject if overall off-CPU activity exceeded 0.5 core or the
sibling exceeded 5%. Counts are normalized by total ticks of the target
CPU. This catches large unrelated loads starting during measurement;
short interrupts, frequency changes and other noise can remain. An
interrupted, excluded or incomplete session supplies no estimates.

Starting with the quotient filters, also sample the measuring thread's
`/proc/thread-self/schedstat` wait counter. Reject the session if runnable
time waiting for a CPU exceeds 1% of elapsed time in any monitored window
or overall. This adds a check for competition on the pinned logical CPU.
It does not measure blocked time, child process wait counters or every
source of interference. The first study and the original NMS plan used
only the off-CPU counters above.

Through `447e680f`, `Session.finish` checked one cumulative CPU sample
then saved a new sample. A synthetic tick between them records 6/101
busy ticks on the sibling for a session that accepted 5/100. The
[regression](test_trial.py) checks both orders. New sessions keep the
sample used by the gate. The separate [Q4 exclusions](columns-plan.md)
involved a discrepancy with elapsed time even though the saved activity
ratios agreed with the gate.

## Retained measurements

Keep one `tar.gz` per accepted session under `benchmarks/evidence/`.
Each has the original `manifest.json` with machine details, commands,
input and binary hashes, and a CSV per comparison. To check and list
per-seed results, including separate bootstrap intervals:

```sh
python3 -B benchmarks/record.py benchmarks/evidence/bf16-primary.tar.gz --show
```

The [reader](record.py) checks the host limits, three seeds, 30 blocks,
arm order, repetitions, output digests and summary arithmetic. It reads
the archive in memory. It can also check a local result directory and
save it with `--save benchmarks/evidence/NAME.tar.gz`. A successful replay
of the statistics assumes the recorded inputs, binaries and observations
are genuine. Rerunning the experiment requires the corresponding plan.

## Inkling expert dots

The [raw-output study](../docs/inkling-dot.md) and [compiler study](../docs/byte-lookup.md)
use two CPU reduction orders, private physical reference packets
and public synthetic controls. These are separate paired comparisons.
Keep the interface, representation and whether packing is charged
with every performance claim. The [offline reader](nv_q8_evidence.py)
reconstructs the scheduled arms and oracle digests for each study,
validates the environment and retained build identities, and recomputes
the paired statistics. It does not require weights, network access
or AVX-512. See [physical replay](../docs/running.md#expert-dots-and-byte-lookups)
for independent checks of the input and reference digests.

| Reader selection | Session names before the optional `-alt` suffix | Plan |
|---|---|---|
| `packed` | `nvq` | [Packing and reuse](nv-q8-plan.md) |
| `direct` | `nvqd` | [Raw matrix and row](nv-q8-direct-plan.md) |
| `merge` | `nvpm` | [Two VEX edits](pin-merge-plan.md) |
| `edges` | `nvpe` | [Single edits and prefix widths](pin-edges-plan.md) |
| `scale` | `nvqs` | [Raw scale and grouping](q8-scale-plan.md) |
| `byte` | `nvb` | [Packed byte lookup](byte-plan.md) |

Use `python3 -BO benchmarks/nv_q8_evidence.py --study byte --show`
or select another row. The columns are name, baseline and candidate
ns/matrix, median paired ratio, two percentile endpoints, and block
loss and tie counts. A suffix `.rejectedN` marks a retained exclusion.
The original `nvq` attempt had a short monitoring window. The first
`nvqs` attempt failed the CPU tick check. The first `nvb-alt` attempt
waited 6,640,433 ns in 557,157,694 ns on the measuring thread.

The `byte` reader also checks the three **excluded** `nvh` attempts
from the [same plan](byte-plan.md). The timing gate allows at most
80 ms discrepancy between each CPU's accumulated ticks at 100 Hz
and elapsed time. CPU 19 accumulated 10,339 ticks in 103.472234927 s,
CPU 1 accumulated 10,334 in 103.448530384 s and CPU 21 accumulated
10,345 in 103.545973868 s. Each was sufficient to fail its session.
[Kernel accounting](https://docs.kernel.org/admin-guide/cpu-load.html)
has limitations. The causes of these discrepancies are unresolved.
There is no accepted prefetch timing or pooled estimate.

## First CPU study

`make evidence` replays **34,110 paired blocks** in 1,137 comparisons
from 26 archives. No model, speech download or target ISA is required
for this replay. `python3 -B benchmarks/evidence.py --show` adds ranges
over seeds and link layouts (baseline and candidate ns/unit, then paired
speedup). Use `record.py --show` on each archive for individual times and
95% intervals. The [study check](evidence.py) requires all planned arms
and layouts and checks the input, output and shared binary hashes across
related trials, including the 41-token counterexample. This is a check
of the recorded data; it cannot establish that the binaries were run.

| Plan | Archives in `benchmarks/evidence` | Comparisons | Results |
|---|---|---:|---|
| [BF16](bf16-plan.md) | `bf16-{primary,controls,stream}` | 216 | [Rows, tails and large arrays](../docs/bf16.md#dense-row-performance) |
| [Converter in inference](smol-plan.md) | `smol` | 6 | [Full-model effect](../docs/llama.md#time-saved-by-conversion-alone) |
| [BF16 matrix](matrix-plan.md) | `matrix-{repro,direct,trees,odd,decode,serial,stock,batch}` | 45 | [Two logit contracts](../docs/matrix.md#whole-model-timing) |
| [RMS](rms-plan.md) | `rms-{mono,double,stereo}` | 90 | [FFmpeg graphs](../docs/rms.md#time-per-graph) |
| [Roots](root-plan.md) | `root-{dynamic,literal,invariant,near,size,stream}` | 384 | [Filter throughput](../docs/root.md#filter-throughput) |
| [FMA](odd-plan.md) | `odd-{hot,mixed,tiny,size,stream}` | 396 | [Half and BF16](../docs/odd.md#row-performance) |

Each name ends in `.tar.gz`. The experiments used CPU 11 on the 9950X,
SMT sibling 27, Linux 6.18.67, microcode `0xb404035`, `amd-pstate-epp`
with the existing `performance` governor and Clang 23.1.5. The first
two BF16 sessions have the [earlier recorded revisions](../docs/bf16.md#dense-row-performance).
All other sessions used `7e8bcbff6d511a3b3872ec98dbdbb2da2292bf7c`.
Each range in the reports describes separate configurations; a range
is not a confidence interval. Intervals use paired block bootstrap
resampling within a single configuration, with no multiple-testing
adjustment. The plans mark the primary comparisons.

### Compiler costs

`python3 -B benchmarks/passes.py --show benchmarks/evidence/passes.json.gz`
replays the [instrumented LLVM measurements](passes-plan.md). `opt`
reports the following wall time in each pass on an expanded module,
median of 30 runs on CPU 11. The no-op control is shown separately.
The last two columns divide pass time by copies and by sites respectively.
Each vector operation or entire chain counts once.

| Pass and workload | Copies | Pass ms | No-op ms | µs/copy | µs/site |
|---|---:|---:|---:|---:|---:|
| `as-if`, constant root fixtures | 4 | 3.90 | 0.60 | 975.0 | 0.85 |
| `as-if-fma`, 24 root loops | 64 | 8.30 | 0.20 | 129.7 | 1.80 |
| `as-if-cuts`, signed chains | 2 | 6.60 | 0.30 | 3300.0 | 2.75 |
| `as-if-odd`, two FMA loops | 512 | 14.20 | 0.10 | 27.7 | 4.62 |
| `as-if-divide`, quotient fixtures | 4 | 5.70 | 0.60 | 1425.0 | 1.35 |

Revision `c79c406d8567b46286c757d03646ce589eb3fb99`, same plugin
SHA-256 as the root and narrow FMA trials:
`2600cc8b42de426570259b60d206a45ffc3db6237848c8ec63f42671cc686938`.
An earlier session was excluded when another CPU reached 72% in an
activity window. The times include timer overhead, exclude backend
compilation, and come from modules rich in matching operations.

## Quotient filters and compiler follow-up

The [filter study](../docs/quotient-results.md) adds 732 comparisons
and 21,960 paired blocks across nine `quotient-*.tar.gz` archives.
`python3 -B benchmarks/quotient_evidence.py --show` checks and lists
them in [plan](quotient-plan.md) order. `make evidence` also runs the
checker. All nine plus `passes-quotient.json.gz` used clean revision
`0a6cda2c16b75ce258dea2b6a4c18f6456761a0c`, CPU 11 and plugin SHA-256
`d6c09d65ed3e8ef5bee64c8da8aa5fa3cf88b42b2ae4b9313743e41498253036`.

The same [compiler protocol](passes-plan.md#quotient-follow-up) with
eight fixture families gave the following medians. Each vector counts as
one site, and each site here has its own function. The original division
fixture is included for reference. Two earlier compiler sessions exceeded
the 1% driver thread wait limit (1.52% and 1.01% in one window each).

| Fixture | Copies | Pass ms | No-op ms | µs/site |
|---|---:|---:|---:|---:|
| `divide` | 4 | 5.80 | .60 | 1.37 |
| `residual` | 5 | 7.90 | .50 | 2.06 |
| `mixed` | 5 | 8.20 | .50 | 2.14 |
| `promote` | 9 | 5.60 | .50 | 1.44 |
| `promote_fma` | 11 | 7.10 | .50 | 1.79 |
| `promote_bits` | 11 | 7.30 | .50 | 1.84 |
| `difference` | 40 | 5.60 | .50 | 1.46 |
| `difference_ext` | 20 | 5.70 | .50 | 1.48 |

## Torchvision and Faster R-CNN

The [NMS plan](nms-plan.md) covers 246 operator comparisons and six
whole-model comparisons at `b27d6335ee10c952492d0fe6cbaa4186d707afbd`.
See [operator and detector results](../docs/nms-results.md) for timings,
attribution, regressions and exclusions. `make evidence` includes
`python3 -B benchmarks/nms_evidence.py`; add `--show` for ranges.
The seven archives are `nms-{real,causes,proposals,head,stress}.tar.gz`
and `detector-{main,alt}.tar.gz`. Each comparison has 30 paired blocks.

## Fixed-pitch BF16 inference

The [follow-up study](tiles-plan.md) adds 36 `tiles-*.tar.gz` archives at
`736b5ab286d1523fb320fac7de84f8fed8fb0b0f`. `make evidence` includes
`python3 -B benchmarks/tiles_evidence.py`. It replays 216 comparisons,
6,480 paired blocks and the child thread's own 14,256 timer and scheduler
observations. Add `--show` to reproduce all [results tables](../docs/tiles-results.md)
in plan order, in milliseconds. The controller was pinned to CPU 6 and
counted as foreign activity. The inference CPU and limits stayed unchanged.

## BF16 FMA

The [row study](bfone-plan.md) and [compiler follow-up](passes-plan.md#bf16-fma-follow-up)
used `3b893538b310029619464578966ea3abd3d206a3`. The 11 `bfone-*.tar.gz`
archives contain 804 comparisons and 24,120 paired blocks. The eight
isolated pass workloads are in `passes-bfone.json.gz`. `make evidence`
includes `python3 -B benchmarks/bfone_evidence.py`; add `--show` for
the 134 groups of six comparisons. See the [results](../docs/bfone-results.md)
for the primary intervals, handwritten controls, layout and size effects,
code generation, compiler time and evidence limits.

## Greedy generation

The [plan](greedy-plan.md) and [results](../docs/greedy-results.md) cover
16 `greedy-*.tar.gz` sessions at `d9266d772531545cce5b83c6b55ae0f6456008d4`.
`make evidence` checks the [complete appendix](../docs/greedy-data.md) with
`python3 -B benchmarks/greedy_evidence.py --verify docs/greedy-data.md`.
It replays 96 comparisons, 2,880 pairs, 6,336 inference samples and 60
trajectories. `--details` prints times, intervals, rates and acceptance
by guess position. Each input number denotes a different prompt.

## Multicore inference

The [plan](team-plan.md) covers the 22 `team-*.tar.gz` archives at
`d8b8ea0a3a95489e793701a48270d5ea85a6850d`. `make evidence` runs
`python3 -B benchmarks/team_evidence.py --verify docs/team-data.md`:
132 comparisons, 3,960 pairs and 42,372 per-worker observations.
See [results and regressions](../docs/team-results.md) and the
[individual intervals](../docs/team-data.md). Every active worker has
its own wait budget. The controller and all SMT siblings count toward
foreign activity.

## Hypot comparisons, correctly-rounded `hypot`, and spatial queries

The [plan](hypot-plan.md) and [results](../docs/hypot-results.md) cover four
`hypot-{kernels,llvm,cr,spatial}.tar.gz` archives at
`175ed41d6ad6e5427777fb3b064a093334244e9e` on CPU 11 (SMT sibling 27).
`make evidence` runs `python3 -B benchmarks/hypot_evidence.py`, replaying
114 comparisons and 3,420 paired blocks across both link layouts and three
seeds, along with the non-bit-exact glibc `libmvec` and scalar FP64 rounding
error controls. Add `--show` to print all range summaries.

## Checking retained bytes

`python3 -BO benchmarks/archives.py` checks every path and byte under
`benchmarks/evidence/` against [the inventory](archives.sha256), including
non-timing inputs to the readers. Small timing changes can leave all
summary statistics intact. Keep the raw records alongside the reader
checks. Changes to the inventory and to the independent CI receipt in
`tools/evidence.sha256` require review with the study. To inspect a
proposed change without modifying either pin, run

```sh
python3 -BO benchmarks/archives.py --list | diff -u benchmarks/archives.sha256 -
```

The pins identify local evidence at a revision. They provide no guarantee
that an observation occurred and no performance guarantee for later sources.
See [the single-cell failure](../docs/verification-tiers.md#when-a-timing-cannot-fit-in-the-session).
