# Measuring a speedup

Write the plan before timing. State the workload, correctness checks,
compiler options, sample count, exclusions and primary metric, and save it
as a jj revision. Report exploratory runs separately. `make exhaustive` is a
correctness test. Its running time says nothing about an encoder.

For a claim that the timed path is proved, follow the
[executable comparison and dispatch checks](../VERIFICATION.md#connecting-a-proof-to-a-timing).
If either link is missing, report the measured performance and the theorem
with their separate scopes.

## Protocol

1. Baseline. Compare against the strongest implementation available with
   the same numerical contract: the best library kernel, compiler output with
   the same flags and target, and the best handwritten kernel, including any
   in this repository. A scalar or double-precision baseline can be reported
   as a second comparison and must be labelled as such. Build both arms from
   the same sources, flags and toolchain. Record the scalar, vector, tail and
   dispatch paths that actually ran.
2. Correctness. Check every output byte before timing. Separate bit-exact
   comparisons from those with a relaxed contract, such as flushed subnormals.
3. Workload. Cover short, cache-resident and streaming sizes, odd lengths
   and misaligned starts. Report the sizes where the candidate loses. For a
   kernel inside a larger program, count its calls and also time the program
   on the same inputs. Report a cold or absent path as a negative result.
4. Host. Pin one physical core, pause other heavy work and apply the
   [host limits](#host-activity).
5. Warmup. Run both arms until successive times are flat, then start
   counting blocks. The [session driver](trial.py) makes one calibrated warmup
   call per arm, which is not always enough. In
   [`nvb.tar.gz`](evidence/nvb.tar.gz) the first comparison of each group
   (`c_stock8` against `c_auto8`, hot) still drifts: both arms take about 30%
   less time at block 30 than at block 1. In its six series the median ratio
   was 1.045–1.062 over the first ten blocks and 1.020–1.040 over the last
   ten. Inspect the series, not only its median.
6. Pairing. Alternate the two arms in random order within each block and
   save the seed. Plan at least 30 blocks, three seeds and two link orders per
   configuration. A block counts once however many iterations it contains.
   Batch short jobs until each arm dominates timer noise. Stage one freshly
   written copy of each shared library per seed with `fresh_libraries` in
   [`fresh.py`](fresh.py) so a single file's cached physical pages cannot bake
   an instruction-cache conflict into every process.
7. Report. Give absolute times for both arms next to every ratio, with
   sizes, regressions, losing blocks and excluded sessions. Keep raw timings.

For a GPU, use device timestamps after warmup and report launch,
synchronization, transfer and total latency separately. Record the device,
driver, dispatch dimensions, queue, buffer residency and workgroup size.
The BF16 Vulkan smoke test expands outputs to 32 bits in host-coherent
buffers and is unsuitable for throughput.

The driver poisons every output byte before each call, outside the reported
time. Studies before `c1695b51` lacked this, which can change cache residency
between studies. A complete write cannot establish how often the kernel ran
inside one call. Use separate translation units without LTO and inspect the
loop in the linked timer. See the
[omitted-work controls](../docs/verification-tiers.md#missing-measurements-and-reader-executions).

On a shared host a long session is rarely accepted whole. [`parts.py`](parts.py) runs a driver in
short parts, each a complete record under the same limits. It repeats a part only if the driver
excluded it for its host, never for another reason, and keeps the list of exclusions in the archive.

### After a refusal

A plan says what blocks a claim. It also says what may follow, before its first session. Where a plan says nothing, this
rule holds, for every session after 2026-12-23 22:30:

- The refused version stays refused. Nobody repeats its sessions to get another verdict.
- One attempt with a changed program may follow. Its plan first says what blocked, what is known of the cause and what
  changes. Seeds, limits, comparisons and decisions stay as they were. If something blocks again, the study ends with
  that result.
- The change must alter the program that the blocking comparison runs, and the plan names the part that the loss is
  thought to come from. Anything else is a repeat.
- The attempt counts from its first timed part. Stopping it, for any reason but one that the driver records about the
  host, is a refusal.
- A new study of the same change to the same function is the same study.
- The plan lists the exploratory timings of the blocking comparison made since the refusal, also those of versions that
  were dropped.
- The refused sessions stay in the archive, and the page reports them, whatever the second attempt shows. A pass after a
  refusal does not show that the change repaired the loss, because noise can do the same.
- Only the reader of the study gives a verdict.

## Statistics

Supply one CSV per workload, layout, seed and machine with one row per block
and columns `block,baseline_ns,candidate_ns,baseline_hash,candidate_hash`.
Use SHA-256 output digests.

```sh
python3 benchmarks/pairs.py .local/results/rgb8.csv
```

[The script](pairs.py) rejects repeated blocks, unequal hashes and invalid
times. It reports the median paired `baseline_ns / candidate_ns` and a
percentile interval from 10,000 block resamples.

- The interval assumes independent blocks. Several archived series drift
  within a session, so it understates the uncertainty.
- Give each cell (seed and layout) its own interval. Across cells, report the
  *range of per-cell intervals*. This envelope has no stated coverage. Do not
  call it a 95% interval. There is no multiple-testing adjustment.
- A range of medians over seeds and layouts is a description of those
  configurations.
- A second session can fall outside that range. With identical machine code,
  [36 of 225 comparisons](../docs/retime.md) had disjoint ranges. Repeat a session
  before relying on a small gain.
- Check the revision, CPU and thread placement in each [archive](evidence).
  A single pinned CPU and a team of workers have different scheduling costs.
  Compare within a study. Do not multiply or rank ratios from different studies.
- The result covers the tested CPU, inputs, compiler and link orders.

## Host activity

Inspect the host first and postpone timing during builds. The Linux harness
samples per-CPU `/proc/stat` ticks between blocks, at least half a second
apart, normalized by the target CPU's ticks. It rejects the session if

| Counter | One window | Whole session |
|---|---:|---:|
| Any other logical CPU | 70% of a core | |
| SMT sibling | 10% | 5% |
| All off-CPU activity | 1.25 cores | 0.5 core |
| Measuring thread runnable but waiting | 1% | 1% |

The wait limit uses `/proc/thread-self/schedstat` and starts with the quotient
filters. The first CPU study and the original NMS plan lack it. Short
interrupts, frequency changes and blocked time can escape these limits. An
interrupted, excluded or incomplete session supplies no estimate. Keep its
record and the reason.

Through `447e680f`, `Session.finish` checked one cumulative sample and then
saved a newer one. The [regression](test_trial.py) covers both orders.

## Retained measurements

Keep one `tar.gz` per accepted session under `benchmarks/evidence/`, with the
original `manifest.json` (machine, commands, input and binary hashes) and a CSV
per comparison. Keep binaries and large datasets out of Git.

```sh
python3 -B benchmarks/record.py benchmarks/evidence/bf16-primary.tar.gz --show
```

The [reader](record.py) checks host limits, seeds, block counts, arm order,
repetitions, output digests and summary arithmetic. Add
`--save benchmarks/evidence/NAME.tar.gz` to archive a local result directory.
`make evidence` runs every reader below without a model, a GPU or the measured
CPU. It checks archived bytes and recomputes statistics. It cannot establish
that the binaries ran or that a time is genuine.

`python3 -BO benchmarks/archives.py` compares every file under
`benchmarks/evidence/` with [the inventory](archives.sha256). Changes to it and
to the [reader inventory](../tools/evidence.sha256) need review with the
study. A reader line gives the SHA-256 of its complete stdout, its exact
command and optionally the IDs it checks. Two spaces separate fields.
`python3 -BO tools/claims.py --replay 008d` runs the matching commands
after checking the review and archive inventories. Inspect a proposed
change to the archive inventory with

```sh
python3 -BO benchmarks/archives.py --list | diff -u benchmarks/archives.sha256 -
```

## Archived studies

Readers print their coverage. `--show` adds times, ratios and per-cell
intervals. Each archive names its revision.

| Study | Reader | Plan | Results |
|---|---|---|---|
| First CPU study | [`evidence.py`](evidence.py) | [below](#first-cpu-study) | [below](#first-cpu-study) |
| Quotient filters | [`quotient_evidence.py`](quotient_evidence.py) | [plan](quotient-plan.md) | [results](../docs/quotient-results.md) |
| Torchvision NMS, Faster R-CNN | [`nms_evidence.py`](nms_evidence.py) | [plan](nms-plan.md) | [results](../docs/nms-results.md) |
| Fixed-pitch BF16 tiles | [`tiles_evidence.py`](tiles_evidence.py) | [plan](tiles-plan.md) | [results](../docs/tiles-results.md) |
| BF16 FMA | [`bfone_evidence.py`](bfone_evidence.py) | [plan](bfone-plan.md) | [results](../docs/bfone-results.md) |
| Greedy generation | [`greedy_evidence.py`](greedy_evidence.py) | [plan](greedy-plan.md) | [results](../docs/greedy-results.md), [data](../docs/greedy-data.md) |
| Multicore inference | [`team_evidence.py`](team_evidence.py) | [plan](team-plan.md) | [results](../docs/team-results.md), [data](../docs/team-data.md) |
| Distances | [`hypot_evidence.py`](hypot_evidence.py) | [plan](hypot-plan.md) | [results](../docs/hypot-results.md) |
| Cube root | [`cbrt_evidence.py`](cbrt_evidence.py) | [plan](cbrt-plan.md) | [results](../docs/cbrt.md) |
| Exponential and logarithm folds | [`explog_evidence.py`](explog_evidence.py) | [plan](explog-plan.md) | [results](../docs/explog.md) |
| Staged reciprocal root | [`staged_evidence.py`](staged_evidence.py) | [plan](staged-plan.md) | [results](../docs/staged-root.md) |
| Direct reciprocal root, x86 | [`direct_x86_evidence.py`](direct_x86_evidence.py) | [plan](direct-x86-plan.md) | [results](../docs/direct-root.md) |
| Shifted cutoffs | [`shifted_evidence.py`](shifted_evidence.py) | [plan](shifted-plan.md) | [plan](shifted-plan.md) |
| Vector exponential | [`exp_evidence.py`](exp_evidence.py) | [plan](exp-plan.md) | [results](../docs/vector-exp.md) |
| Q4 columns | [`columns_evidence.py`](columns_evidence.py) | [plan](columns-plan.md) | [results](../docs/q4-columns.md) |
| Ordered RMSNorm | [`mean_evidence.py`](mean_evidence.py) | [plan](mean-plan.md) | [results](../docs/ordered-mean.md) |
| Ordered compiler pass | [`ordered_evidence.py`](ordered_evidence.py) | [plan](ordered-plan.md) | [results](../docs/ordered-llvm.md) |
| Expert dots | [`nv_q8_evidence.py`](nv_q8_evidence.py) | [below](#inkling-expert-dots) | [below](#inkling-expert-dots) |

## First CPU study

`python3 -B benchmarks/evidence.py --show` lists ranges over seeds and link
layouts. The [study check](evidence.py) requires all planned arms and layouts
and compares input, output and binary hashes across related trials.

| Plan | Archives | Results |
|---|---|---|
| [BF16](bf16-plan.md) | `bf16-{primary,controls,stream}` | [Rows, tails and large arrays](../docs/bf16.md) |
| [Converter in inference](smol-plan.md) | `smol` | [Full-model effect](../docs/llama.md#time-saved-by-conversion-alone) |
| [BF16 matrix](matrix-plan.md) | `matrix-{repro,direct,trees,odd,decode,serial,stock,batch}` | [Two logit contracts](../docs/matrix.md#whole-model-timing) |
| [RMS](rms-plan.md) | `rms-{mono,double,stereo}` | [FFmpeg graphs](../docs/rms.md) |
| [Roots](root-plan.md) | `root-{dynamic,literal,invariant,near,size,stream}` | [Filter throughput](../docs/root.md) |
| [Repeats](retime-plan.md) | `retime-*` | [Second sessions](../docs/retime.md) |
| [FMA](odd-plan.md) | `odd-{hot,mixed,tiny,size,stream}` | [Half and BF16](../docs/odd.md) |

These ran on CPU 11 of the 9950X (SMT sibling 27), Linux 6.18.67, microcode
`0xb404035`, `amd-pstate-epp` with the `performance` governor and Clang 23.1.5.

### Compiler costs

`python3 -B benchmarks/passes.py --show benchmarks/evidence/passes.json.gz`
replays the [instrumented LLVM measurements](passes-plan.md): wall time in
each pass on an expanded module, median of 30 `opt` runs on CPU 11 at
`c79c406d`. Each vector operation or entire chain counts as one site.

| Pass and workload | Copies | Pass ms | No-op ms | µs/copy | µs/site |
|---|---:|---:|---:|---:|---:|
| `as-if`, constant root fixtures | 4 | 3.90 | 0.60 | 975.0 | 0.85 |
| `as-if-fma`, 24 root loops | 64 | 8.30 | 0.20 | 129.7 | 1.80 |
| `as-if-cuts`, signed chains | 2 | 6.60 | 0.30 | 3300.0 | 2.75 |
| `as-if-odd`, two FMA loops | 512 | 14.20 | 0.10 | 27.7 | 4.62 |
| `as-if-divide`, quotient fixtures | 4 | 5.70 | 0.60 | 1425.0 | 1.35 |

The times include timer overhead, exclude backend compilation and come from
modules rich in matching operations. The same command on
`passes-quotient.json.gz` and `passes-bfone.json.gz` replays the later passes.

## Inkling expert dots

The [raw-output study](../docs/inkling-dot.md) and
[compiler study](../docs/byte-lookup.md) use two CPU reduction orders, private
physical reference packets and public synthetic controls. State the interface,
the representation and whether packing is charged with every claim. The
[reader](nv_q8_evidence.py) reconstructs the scheduled arms and oracle digests
and recomputes the paired statistics. See
[physical replay](../docs/running.md#expert-dots-and-byte-lookups) for the
separate input checks.

| `--study` | Session names before the optional `-alt` suffix | Plan |
|---|---|---|
| `packed` | `nvq` | [Packing and reuse](nv-q8-plan.md) |
| `direct` | `nvqd` | [Raw matrix and row](nv-q8-direct-plan.md) |
| `merge` | `nvpm` | [Two VEX edits](pin-merge-plan.md) |
| `edges` | `nvpe` | [Single edits and prefix widths](pin-edges-plan.md) |
| `scale` | `nvqs` | [Raw scale and grouping](q8-scale-plan.md) |
| `byte` | `nvb` | [Packed byte lookup](byte-plan.md) |

`python3 -BO benchmarks/nv_q8_evidence.py --study byte --show` prints the
name, baseline and candidate ns/matrix, median paired ratio, two percentile
endpoints, and block loss and tie counts.

A suffix `.rejectedN` marks a retained exclusion. The first `nvq` attempt had a
short monitoring window, the first `nvqs` attempt failed the CPU tick check and
the first `nvb-alt` attempt exceeded the thread wait limit. All three `nvh`
prefetch attempts failed the [check](paired_evidence.py) that each CPU's
accumulated ticks agree with elapsed time within 80 ms. The causes are
unresolved, and [kernel accounting](https://docs.kernel.org/admin-guide/cpu-load.html) has known
limits. There is no accepted prefetch timing or pooled estimate.
