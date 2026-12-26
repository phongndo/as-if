# Optimization portfolio

Which results could move into a compiler, a runtime or a library?
The [ranking](#ranked-candidates) links each candidate to its evidence and risks.

Run `python3 -BO benchmarks/portfolio.py` to [recompute the tables](../benchmarks/portfolio.py).
The reader matches comparisons to their archived workloads and checks the
printed times, ratios and loss counts. It also checks the four T4 studies,
including setup costs for the projection. The [tests](../benchmarks/test_portfolio.py)
substitute results from other arms, omit blocks and change the pairing.
Use the study readers for build identity, output checks and confidence intervals.

## How to read the numbers

* A [ratio](../benchmarks/pairs.py) divides baseline by candidate time
  within each block. Times and ratios are separate medians of that
  pairing. Losses count blocks with ratio below one. Blocks can correlate.
* CPU ranges normally cover six medians on one core of a Ryzen 9 9950X,
  three seeds in two link orders with 30 paired blocks each. Some studies
  vary captured inputs instead of seeds. GPU times come from one shared
  Tesla T4. See the [protocol](../benchmarks/README.md) and linked studies
  for controls, exclusions and uncertainty.
* Studies differ in revision, core, workload and [proof coverage](claim-coverage.md).
  Do not chain ratios or infer model speed from kernel times.
  [Repeats](retime.md) show why a gain below about 15% needs a second session.

## Comparisons of a square root or a quotient

The [square-root](root.md) and [quotient](divide.md) rules preserve the Boolean
result under nearest-even rounding and gradual underflow, including NaNs and
both zeros. Flags, traps and errno are excluded. Lean checks generated
expressions. [Alive2](refinement.md) covers the listed IR queries, with
`noundef` BF16 root inputs. Five binary32 quotient queries at 0.3 remain
unknown. The pass declines eight of twelve binary64 quotient comparisons.
Matching and code generation remain outside those proofs.

The control is the same binary32 loop vectorized by LLVM. Literal `c`
is the next value above 1.5. [Short quotient rows](../benchmarks/quotient-plan.md)
offset each input by one float and the output by three bytes.

| Case | Baseline → candidate, ns per element | Ratio | Losses |
|---|---:|---:|---:|
| [`sqrt(x) < c`, 2,048](../benchmarks/evidence/root-literal.tar.gz) | 0.0534–0.0536 → 0.0156–0.0169 | 3.166–3.416 | 0/180 |
| [Same, 17](../benchmarks/evidence/root-size.tar.gz) | 0.153–0.159 → 0.099–0.123 | 1.248–1.571 | 0/180 |
| [Same, stream of 8,388,608](../benchmarks/evidence/root-stream.tar.gz) | 0.0626–0.0631 → 0.0605–0.0625 | 1.008–1.035 | 36/180 |
| [`sqrt(x) < y`, 2,048](../benchmarks/evidence/root-dynamic.tar.gz) | 0.0545–0.0562 → 0.0271 | 2.003–2.056 | 0/180 |
| Same, 17 | 0.102–0.109 → 0.109 | 0.935–1.000 | 139/180 |
| Same, stream of 8,388,608 | 0.118–0.121 → 0.119–0.121 | 0.983–0.992 | 151/180 |
| [`x/y > 1`, 2,048](../benchmarks/evidence/quotient-power.tar.gz) | 0.0337–0.0340 → 0.0148–0.0149 | 2.260–2.291 | 0/180 |
| `x/y > 0.5`, 2,048 | 0.0337–0.0340 → 0.0174–0.0175 | 1.922–1.950 | 0/180 |
| [Same, 257, offset](../benchmarks/evidence/quotient-size.tar.gz) | 0.0335–0.0437 → 0.0283–0.0394 | 1.025–1.181 | 0/180 |
| Same, 7, offset | 0.460–0.471 → 0.586–0.602 | 0.784–0.786 | 180/180 |
| [Same, stream of 8,388,608](../benchmarks/evidence/quotient-stream.tar.gz) | 0.121–0.122 → 0.121–0.123 | 0.995–0.998 | 120/180 |
| [`x/y > 0.3f` via binary64, 2,048](../benchmarks/evidence/quotient-decimal.tar.gz) | 0.0327–0.0332 → 0.0644–0.0654 | 0.506–0.508 | 180/180 |

[Comparing with one](quotient-results.md) was timed only at 2,048 pairs.
In 136 of 180 blocks an arm fell below the planned 0.5 ms. The alternative
split scaling for `0.3f` drifted from a loss to a gain within the run.
On repeat the [literal root](../benchmarks/evidence/retime-root-literal.tar.gz) gave
3.000–3.009× and its [stream](../benchmarks/evidence/retime-root-stream.tar.gz)
0.983–0.994×. Cost rules for short rows and a safe lowering for
[possibly undefined BF16 inputs](compiler-audit.md#bf16-loads-that-llvm-flushes)
remain open.

## Correct BF16 fused multiply-add

Promoting BF16 FMA to binary32 and rounding again fails on
[732,836,715,056 of 278,189,309,952,000 ordered finite triples](bfone.md#how-often-does-double-rounding-change-the-answer).
[LLVM #131531](https://github.com/llvm/llvm-project/issues/131531) already
proposed a different one-FMA repair. The [rule here](bfone.md) covers all
triples, quieting a wide NaN and keeping its sign and high payload.

[The timings](bfone-results.md) compare exact implementations on 4,096
ordinary triples unless noted. Stock LLVM can return different words.
The earlier pass and the fastest hot control use two directed FMAs.

| Case | Baseline → candidate, ns per element | Ratio | Losses |
|---|---:|---:|---:|
| [Handwritten `zen_dual` → packed pass](../benchmarks/evidence/bfone-hot.tar.gz) | 0.0407–0.0411 → 0.0459–0.0463 | 0.883–0.891 | 180/180 |
| Earlier pass → packed `as-if-bfpack` | 0.0725–0.0730 → 0.0455–0.0462 | 1.581–1.591 | 0/180 |
| Earlier pass → unpacked `as-if-bfone` | 0.0726–0.0729 → 0.0909–0.0912 | 0.798–0.801 | 180/180 |
| [Earlier pass → packed, stream of 16,777,216](../benchmarks/evidence/bfone-stream.tar.gz) | 0.1767–0.1779 → 0.1664–0.1674 | 1.061–1.069 | 2/180 |
| [Same passes, 17, two-byte offset](../benchmarks/evidence/bfone-size.tar.gz) | 0.248–0.252 → 0.294–0.298 | 0.838–0.849 | 180/180 |
| Same, 3, two-byte offset | 1.027–1.030 → 1.551–1.554 | 0.661–0.664 | 180/180 |
| Handwritten `zen_pack` → packed pass, 17, two-byte offset | 0.125–0.143 → 0.296–0.298 | 0.418–0.482 | 180/180 |
| Earlier `pair` → packed pass, 3, two-byte offset | 0.501–0.522 → 1.550–1.576 | 0.322–0.336 | 180/180 |

On repeat the packed pass again lost every [hot block to `zen_dual`](../benchmarks/evidence/retime-bfone-hot.tar.gz)
(0.877–0.892×). Its [stream ratio against the earlier pass](../benchmarks/evidence/retime-bfone-stream.tar.gz)
fell to 1.021–1.025×. [Short-row results](retime.md#what-moved) varied with
link order. The x86-64 FMA passes decline
[one-lane loads requiring a freeze](compiler-audit.md#bf16-loads-that-llvm-flushes),
leaving the stock subnormal error in place.

## RMSNorm with the serial result

A [distance bound](ordered-mean.md#a-certificate-in-representable-steps)
certifies that the parallel mean narrows to the serial result. Ambiguous
rows replay in order. The [proof](../AsIf/Optimizations/OrderedStripes.lean)
covers nonnegative terms without NaNs. [The pass](ordered-llvm.md#results-and-controls)
competes with a handwritten guard and eight serial sums side by side.
Stock Clang and ggml are weaker serial controls.

Captured rows stay fixed across seeds in both the pass study
([main](../benchmarks/evidence/ordered.tar.gz), [alternate](../benchmarks/evidence/ordered-alt.tar.gz))
and the [handwritten study](ordered-mean.md#paired-results)
([main](../benchmarks/evidence/mean.tar.gz), [alternate](../benchmarks/evidence/mean-alt.tar.gz)).

| 400 calls from one Inkling 2 Mini decode step | Baseline → candidate, µs | Ratio | Losses |
|---|---:|---:|---:|
| Pass against handwritten guarded code | 77.0–84.1 → 76.9–84.0 | 0.993–1.005 | 118/180 |
| Pass against 8-row tiles | 390.9–395.4 → 77.1–84.2 | 4.705–5.088 | 0/180 |
| Pass against stock Clang | 478.2–484.2 → 77.4–84.8 | 5.706–6.212 | 0/180 |
| Handwritten against ggml | 457.6–460.5 → 76.7–82.6 | 5.569–5.987 | 0/180 |

| Pass on other shapes | Baseline → candidate, µs | Ratio | Losses |
|---|---:|---:|---:|
| 128 rows of 2,304, against 8-row tiles | 32.0–32.2 → 21.5–21.7 | 1.471–1.488 | 0/180 |
| Same shape, 16 rows replayed, against tiles | 31.95–32.38 → 37.03–37.14 | 0.861–0.871 | 180/180 |
| 128 rows of 32, against tiles | 0.451–0.456 → 0.532–0.534 | 0.846–0.856 | 180/180 |
| All 16 rows of 2,304 replayed, against Clang | 16.05–16.09 → 17.40–17.44 | 0.923–0.924 | 180/180 |
| Same, against tiles | 3.01–3.02 → 17.40–17.42 | 0.173–0.174 | 180/180 |
| 40 MiB of input, against Clang | 5,041–5,049 → 2,273–2,317 | 2.173–2.220 | 0/180 |

Against stock Clang on the capture, 61 blocks had an arm below 0.5 ms.
See [excluded runs](../benchmarks/ordered-exclusions.md). Transfer depends
on replay rates, threading and CPU. [Signed sums and dots](ordered-sums.md)
have a related proof and no archived timing.

## Reciprocal of a rounded square root

`1.0f/sqrtf(x)` rounds twice. The CPU kernel keeps the rounded root and
uses an estimate and four FMAs for its reciprocal. The [correction](staged-root.md#a-sharp-seed-condition)
requires a bounded seed. The estimate instruction, exceptional paths and
[late LLVM pass](staged-root.md#late-llvm-lowering) were tested. The map
matched native operations on all binary32 words on Zen 5. Both compiler
baselines below are compared with the same LLVM pass.

| Case | Baseline → candidate, ns per element | Ratio | Losses |
|---|---:|---:|---:|
| [Native → kernel, 4,096 hot](../benchmarks/evidence/staged-inverse.tar.gz) | 0.0818–0.0883 → 0.0659–0.0665 | 1.240–1.333 | 0/180 |
| Same, dependent chain | 0.2914–0.2924 → 0.4445–0.4452 | 0.655–0.656 | 180/180 |
| [Clang → pass, 4,096 hot](../benchmarks/evidence/staged-late.tar.gz) | 0.0849–0.0960 → 0.0667–0.0693 | 1.246–1.384 | 0/180 |
| Same, one-float offset | 0.0845–0.0915 → 0.0664–0.0667 | 1.282–1.377 | 0/180 |
| GCC → pass, 4,096 hot | 0.0821–0.0862 → 0.0666–0.0671 | 1.238–1.281 | 0/180 |
| Clang → pass, 16 | 0.094–0.105 → 0.094–0.117 | 0.889–0.999 | 167/180 |
| GCC → pass, 16 | 0.0937–0.0942 → 0.0941–0.1171 | 0.801–1.001 | 144/180 |
| Clang → pass, stream of 16,777,216 | 0.185–0.187 → 0.185–0.187 | 0.996–1.002 | 95/180 |
| Clang → pass, softened force | 0.119–0.121 → 0.142–0.143 | 0.843–0.854 | 180/180 |
| Clang → pass, 4,096 positive subnormals | 0.2072–0.2074 → 0.2429–0.2465 | 0.840–0.851 | 180/180 |

For softened force, 121 blocks had an arm below 0.5 ms. A [repeat](../benchmarks/evidence/retime-staged-late.tar.gz)
with [build changes](retime.md#limits) gave 1.232–1.307× against Clang on
hot independent inputs and another loss on force.

A [T4 algorithm](staged-root.md#sharing-the-estimate-on-a-physical-t4)
shares an estimate between both operations. For four feedback chains per
thread, [three seed medians](../benchmarks/evidence/cubic/asif-cubic-times.00)
gave 0.2496–0.2535 ms for ordinary source and 0.2737–0.2744 ms for the
planned three-guard version (0.910–0.912×). Keeping only the final word
took 0.2068–0.2133 ms (1.202–1.206×). Maps and normalization stayed near parity.

## Reciprocal square root rounded once

For positive finite binary32 inputs, [binary64 square root and division
then narrowing](direct-root.md#where-a-wider-calculation-is-safe) give the
correctly rounded reciprocal root. The byte proofs of widening assume
nearest rounding with DAZ and FTZ clear. The shorter binary32 corrections
require [relative seed bounds](direct-root.md#skip-exponent-reduction-on-x86)
of 2⁻¹⁴ for AVX-512 and 3/8192 after the AVX2 lift.

Serial widening is weak. The stronger reduced kernel wins at 16 lanes
on hot data. See [accepted runs](../benchmarks/direct-x86-plan.md#rejection-and-repeat-protocol)
at 16 lanes ([main](../benchmarks/evidence/dx16-core.tar.gz),
[alternate](../benchmarks/evidence/dx16-core-alt.tar.gz)) and eight lanes
([main](../benchmarks/evidence/dx8-core.tar.gz),
[alternate](../benchmarks/evidence/dx8-core-alt.tar.gz)). CPU times
cover 4,096 inputs in ns per element or 16,777,216 in ms per stream.

| Case | Baseline → candidate | Ratio | Losses |
|---|---:|---:|---:|
| 16 lanes, hot, reduced → unscaled | 0.0598–0.0604 → 0.0636–0.0637 ns | 0.939–0.952 | 180/180 |
| 16 lanes, hot, widening → unscaled | 0.2735–0.2762 → 0.0617–0.0621 ns | 4.428–4.490 | 0/180 |
| 16 lanes, stream, widening → unscaled | 4.76–4.78 → 3.74–3.76 ms | 1.267–1.273 | 0/180 |
| 8 lanes, hot, reduced → unscaled | 0.166–0.167 → 0.143–0.144 ns | 1.153–1.159 | 0/180 |
| 8 lanes, all subnormal, widening → multiply wrapper | 0.528–0.530 → 0.778–0.880 ns | 0.610–0.680 | 180/180 |
| 8 lanes, all subnormal, widening → conversion wrapper | 0.5311–0.5319 → 0.2843–0.2847 ns | 1.866–1.870 | 0/180 |
| T4 force, 40,960 particles, CUDA intrinsic → normal-only | 11.552 → 9.488 ms | 1.244 | 13/90 |
| T4 force, 20,480 particles, CUDA intrinsic → normal-only | 2.876 → 2.246 ms | 1.287 | 0/90 |

The [conversion wrapper](direct-root.md#avoid-subnormal-arithmetic-on-avx2)
has separate [main](../benchmarks/evidence/dx-lifts.tar.gz) and
[alternate](../benchmarks/evidence/dx-lifts-alt.tar.gz) records.
The [force rows](../benchmarks/evidence/force/asif-force-times.00) pool
90 shuffled blocks each at tile 128, unroll four. [Softening](direct-root.md#tiled-force-calculation)
guarantees normal inputs to the upward correction. At 40,960 particles
dividing the two median times gives 1.218.
[General T4 maps and normalization](../benchmarks/evidence/direct/asif-direct-times.00)
stayed near parity. A normal-only CUDA control and a CPU binary64 estimate
with Newton refinement remain unmeasured.

## NVFP4 expert dots

The [kernels](inkling-dot.md#what-was-faster) target ggml's eight-lane
x86 order. Lean covers scale conversions and limits on splitting a fused
update. The C kernels were checked against an integer reference. The
installed ggml row uses 256-bit `vpmaddubsw` without VNNI. This project's
first four-row raw kernel already uses VNNI.

Three captures enter the [packed](../benchmarks/evidence/nvq.tar.gz)
([alt](../benchmarks/evidence/nvq-alt.tar.gz)), [raw](../benchmarks/evidence/nvqd.tar.gz)
([alt](../benchmarks/evidence/nvqd-alt.tar.gz)) and [grouped](../benchmarks/evidence/nvqs.tar.gz)
([alt](../benchmarks/evidence/nvqs-alt.tar.gz)) studies. Times include
activation preparation after Q8 encoding. Routing is excluded. Only the
last row includes packing. Streaming cycles through 64 copies.

| Gate/up matrix, one thread | Reused, µs | Ratio | Losses | Streamed, µs | Ratio | Losses |
|---|---:|---:|---:|---:|---:|---:|
| First raw → packed, 16 rows | 90.4–91.4 → 47.8–48.4 | 1.878–1.901 | 0/180 | 171.8–174.9 → 53.8–54.9 | 3.136–3.227 | 0/180 |
| ggml → packed, 16 rows | 175.9–176.3 → 48.0–48.6 | 3.620–3.675 | 0/180 | 180.0–180.9 → 55.3–55.9 | 3.230–3.256 | 0/180 |
| ggml → raw, grouped, GCC | 176.7–177.4 → 73.2–73.8 | 2.401–2.416 | 0/180 | 179.1–179.5 → 149.7–150.2 | 1.195–1.200 | 0/180 |
| ggml → raw, one row, GCC | 177.0–177.3 → 114.2–114.8 | 1.543–1.549 | 0/180 | 180.6–181.1 → 121.0–121.4 | 1.488–1.493 | 0/180 |
| ggml → pack on every call | 174.2–176.0 → 214.0–244.9 | 0.711–0.819 | 180/180 | unmeasured | — | — |

The packed kernel lacks a direct pairing with grouped GCC. Grouping
on reused weights gave 1.154–1.161× under GCC and 0.975–0.980× under Clang.
See [short samples and exclusions](inkling-dot.md#evidence-limits).
VNNI-enabled ggml and multithreaded routing remain open.

A [byte-shuffle pass](byte-lookup.md) removes a mask in the packed loop.
Across [main](../benchmarks/evidence/nvb.tar.gz) and
[alternate](../benchmarks/evidence/nvb-alt.tar.gz) layouts it gave 1.038–1.052×
against Clang (38.3–40.0 → 36.4–38.2 µs), 1.004–1.007× on streams and
0.998–1.001× against handwritten intrinsics on reused weights. Both arms
drifted. In the primary pairing 222 of 360 arm times fell below 0.5 ms.
The last ten blocks gave 1.020–1.040×.

## Q4 weights interleaved for 16 dot products

The [fusion guard](q4-columns.md) preserves the ordered score under
scale restrictions. [Byte proofs](q4-columns.md#the-tile-from-its-machine-code)
cover standalone tiles for one and eight tokens. The timed functions have
other inlined copies.

[Complete SmolLM2-135M forward passes](q4-columns.md#complete-forward-passes)
use three 41-token inputs and two layouts
([main](../benchmarks/evidence/columns-main.tar.gz),
[reverse](../benchmarks/evidence/columns-reverse.tar.gz)).
Loading, packing and restoring the cache are outside the clock.

| Comparison | Baseline → candidate, ms | Ratio | Losses |
|---|---:|---:|---:|
| Prefill, packed rows → guarded columns | 19.26–19.38 → 14.35–14.46 | 1.339–1.343 | 0/180 |
| Prefill, packed rows → columns without fusion | 19.20–19.31 → 14.79–14.88 | 1.294–1.305 | 0/180 |
| Prefill, columns without fusion → guarded | 14.83–14.88 → 14.35–14.48 | 1.024–1.036 | 0/180 |
| Eight decode steps, packed rows → guarded columns | 12.69–12.76 → 12.54–12.64 | 1.005–1.017 | 50/180 |
| Same, columns without fusion → guarded | 12.49–12.53 → 12.55–12.59 | 0.992–0.998 | 113/180 |

Layout accounts for most of the prefill gain over this project's rows.
A comparison with repacked llama.cpp and thread scaling remain open.

## Non-maximum suppression

Given the same order, positive mask width and equal hit tests for each
earlier/later pair, the [scan](nms.md#greedy-order) preserves the ordered
survivor list. Skipping a stable sort requires descending scores.
[Area guards](nms.md#one-guard-for-all-pairs) depend on the threshold and
exclude negative zero. Sorting, dispatch and compiled code are tested.

| Case | Baseline → candidate | Ratio | Losses |
|---|---:|---:|---:|
| [Six calls per image, rebuilt scalar torchvision → planned forward](../benchmarks/evidence/nms-real.tar.gz) | 533–672 → 39–48 µs | 13.537–13.964 | 0/180 |
| [Layout and vector scan, original arithmetic and sort](../benchmarks/evidence/nms-causes.tar.gz) | 540–672 → 80–93 µs | 6.743–7.267 | 0/180 |
| Original → floored threshold and guarded FMA, sort shortcut in both | 51.6–63.9 → 39.0–47.5 µs | 1.328–1.354 | 0/180 |
| Floored threshold with division → guarded FMA, library sort in both | 69.4–76.1 → 68.7–75.3 µs | 1.007–1.014 | 7/180 |
| Reverse → planned forward, same guards and sort shortcut | 30.7–37.6 → 39.5–48.5 µs | 0.752–0.784 | 180/180 |
| [Guard fails on last of 257 boxes, scalar → forward](../benchmarks/evidence/nms-stress.tar.gz) | 44.8–44.9 → 48.3–48.4 µs | 0.925–0.929 | 180/180 |
| Whole Faster R-CNN, installed wheel → forward | 2,590–3,408 → 2,587–3,406 ms | 1.00007–1.00079 | 69/180 |

The [detector](nms-results.md#faster-r-cnn) shows no practical gain on
three images across [main](../benchmarks/evidence/detector-main.tar.gz)
and [alternate](../benchmarks/evidence/detector-alt.tar.gz) layouts.
Reverse was timed only in the operator study. Five of the six paired
detector intervals include one.
[Two stress and four detector sessions](nms-results.md#reproduce-and-audit)
failed activity limits and their raw data were discarded.

## Vector exponential with correct rounding

[Every binary32 word](../tests/kernels/expf/results.gz) was tested in
two input layouts against an [MPFR-based reference](vector-exp.md).
The fitted kernels and narrowed glibc vector binary64 `exp` passed,
including the stated NaN convention, on these builds.

[Compact and offset arrays](../benchmarks/exp-plan.md#fixtures) use
negative inputs. Times cover 12 configurations across Clang
([main](../benchmarks/evidence/xp-clang.tar.gz),
[alternate](../benchmarks/evidence/xp-clang-alt.tar.gz)) and GCC
([main](../benchmarks/evidence/xp-gcc.tar.gz),
[alternate](../benchmarks/evidence/xp-gcc-alt.tar.gz)).

| Case | Baseline → candidate, ns per value | Ratio | Losses |
|---|---:|---:|---:|
| 4,096, narrowed glibc → `rn8x8` | 0.386–0.405 → 0.218–0.227 | 1.701–1.862 | 0/360 |
| Same, 4,112, one-float offset | 0.402–0.411 → 0.218–0.227 | 1.771–1.887 | 0/360 |
| Same, stream of 10,485,760 | 0.391–0.397 → 0.241–0.249 | 1.577–1.644 | 0/360 |
| 4,096, alternative table `rn8x16` → `rn8x8` | 0.216–0.228 → 0.217–0.226 | 0.995–1.013 | 122/360 |
| 4,096, narrowed glibc → `rn4x2` | 0.500–0.519 → 0.489–0.511 | 0.980–1.057 | 134/360 |

glibc's 16-lane binary32 `expf` took 0.140–0.145 ns per value and fails
correct rounding. A SLEEF comparison at matching accuracy remains open.

## Selective recomputation in a greedy output layer

[Discard bounds](exact-head.md#an-exact-decision-with-precomputed-weight-summaries)
allow selective recomputation on a restricted BF16 grid. The output is
the maximal exact dot and its least winning index. Sampling and full
score arrays require a different contract.

The [T4 pilot](../benchmarks/projection-plan.md) compares backends on a
151,936 × 4,096 Qwen3-8B matrix. [Both paths](../tests/colab/head.cu)
construct intervals and refine contenders. The comparison cannot isolate
the benefit of pruning. On the primary batch of 16 saved queries, DP4A
took **39.43–39.46 ms** against **4.36–4.41 ms** for integer cuBLAS
GemmEx. DP4A lost every block. Repeating the first query alone reversed
the outcome, 2.51–2.52 against 3.23–3.28 ms.

[Device times](../benchmarks/evidence/projection/t4.csv) are three
separate seed medians on prepacked resident data. [Setup](../tests/colab/evidence/t4-projection.txt)
included one recorded 8.585 s weight pack, 2.039 ms to pack all 16 queries
and 407.45 ms upload, all outside the [timed region](../benchmarks/projection.py).

## Not timed

* [Omitting a sum](ordered-loss.md#exactly-when-can-the-sum-be-replaced-by-one)
  when its final narrowing is guaranteed to be one. The hit rate and the
  cost of the test are unknown.
* [Small-angle sinπ](tiny-sinpi.md) with one exact product then rounding,
  up to a sharp cut.
* [Sparse probes of a summation order](projection-order.md#how-many-sparse-tests-does-a-fixed-tree-need)
  to reject incompatible schedules across batch shapes.

## Ranked candidates

**A library call with a checked implementation.** The [earlier SciPy
measurements](ndimage-lines.md) used GCC and the helper proof covered
Clang. The [linked comparison](ndimage-linked.md) checks the Clang
helper during complete structural similarity and labeling calls. It
beats stock builds. The earlier, faster patch also has an
[overlap counterexample](line-visibility.md). Even the checked path can
change the final words when [one page occurs twice](ndimage-linked.md#one-page-in-two-rows).
The next experiment should preserve stock visits and measure how much
copying can be eliminated within each visit.

**A minimum that did not select the fastest implementation.** The
[masked BF16 loop](bf16-masked.md) has a precise lower bound on active
reads after the hardware probe. The simpler fallback wins on several
workloads, even when masking cuts the number of active lanes. The
result supports keeping both as experiments.

For these entries the [paired study readers](../benchmarks/study_tables.py)
check the complete comparison tables linked from the studies.
`python3 -BO benchmarks/study_tables.py filters` checks the library
results and `python3 -BO benchmarks/study_tables.py bf16` the conversion.

This judgement weighs proof scope, performance against realistic alternatives,
regressions and distance to an upstream patch.

| | Technique | Transfer target | Correctness evidence | Measured comparison | Blocker | Whole-call evidence |
|---:|---|---|---|---|---| --- |
| 1 | [Uniform filtering of independent lines](ndimage-linked.md) | SciPy | Buffer model, decoded Clang helper, sampled caller | Beat stock and lost to the earlier patch on every main scene | Short lines, copy cost, hidden overlap | Complete SSIM on both images and thresholding with labeling beat all stock builds |
| 2 | [Fold `sqrt(x) < c`, `x/y > 1`](#comparisons-of-a-square-root-or-a-quotient) | LLVM, GCC | Boolean results | Against LLVM at 2,048 elements, literal 3.000–3.416× over two sessions and quotient 2.260–2.291× | Short quotient samples, BF16 freeze, cost rule | Literal root falls to 0.983–0.994× on the repeated stream |
| 3 | [Correct BF16 FMA lowering](#correct-bf16-fused-multiply-add) | LLVM | All triples in the model | Packed pass loses to handwritten two-FMA code in both sessions | Existing proposal, one-lane loads, other targets | No caller measured |
| 4 | [Parallel RMSNorm, serial result](#rmsnorm-with-the-serial-result) | llama.cpp, LLVM | Guarded nonnegative sums | 4.705–5.088× over tiles on captured calls, parity with handwritten guard | Short rows and frequent replay lose | Captured calls replayed outside the model |
| 5 | [NVFP4 packed and grouped dots](#nvfp4-expert-dots) | llama.cpp, SGLang | Scale arithmetic | 1.878–1.901× over first raw VNNI kernel on reused weights | No packed vs grouped pairing, packing cost | Hot weights, no model invocation |
| 6 | [Reciprocal of a rounded root](#reciprocal-of-a-rounded-square-root) | LLVM, GCC, XLA | Bounded estimate correction | Hot pass 1.232–1.384× against Clang over two sessions | Force and short rows lose | No caller measured |
| 7 | [Q4 column layout](#q4-weights-interleaved-for-16-dot-products) | llama.cpp, SGLang | Fusion guard and standalone tiles | Prefill 1.339–1.343× over own rows, decode near parity | No llama.cpp comparison | Loading and packing excluded. At fixed layout, fusion gives 1.024–1.036× prefill and 0.992–0.998× decode |
| 8 | [Directly rounded reciprocal root](#reciprocal-square-root-rounded-once) | Math libraries, Triton | Widening and conditional corrections | 0.939–0.952× at 16 lanes and 1.153–1.159× at eight against reduced kernel | Seed qualification, unmatched CUDA domains | No caller measured |
| 9 | [Vector exponential](#vector-exponential-with-correct-rounding) | Math libraries, XLA | All words tested | 1.701–1.862× over narrowed glibc, parity with alternative table | Library contract and comparisons | No caller measured |
| 10 | [NMS threshold arithmetic](#non-maximum-suppression) | torchvision | Ordered list under scan premises | 1.328–1.354× for floor and guarded FMA with the same scan and sort shortcut | No practical detector gain | Detector ratio 1.00007–1.00079× |
| 11 | [Masked shuffle to one permute](byte-lookup.md) | LLVM | Defined bytes | 1.038–1.052× over Clang, parity with intrinsics | Unresolved drift | No caller measured |
| 12 | [Greedy output bounds](#selective-recomputation-in-a-greedy-output-layer) | SGLang | Discard rule | DP4A faster for one query, takes about nine times as long as integer cuBLAS for 16 | Both arms prune, primary batch loses | Projection comparison only. A [different index study](index-search.md#what-the-saved-runs-tell-us) got 62/62 winners with 0/62 vectors enclosed |
| 13 | [Selective repair of BF16 conversion](bf16-masked.md) | ggml, CPU runtimes | Decoded function and post-probe read bound | Beat every exact alternative only on the raw-word workload | Loses to the original on spread and all-ambiguous inputs | Checked row dispatch, no model measured |
