# Optimization portfolio

Which of these results could move into a compiler, a runtime or a library? Each
section gives the change, what is proved, the measured times and what still
blocks adoption. The [ranked table](#ranked-candidates) is at the end.

## How to read the numbers

* A ratio is baseline time divided by candidate time. Below one is a loss.
* CPU rows use one core of one Ryzen 9 9950X. A range covers the medians of six
  cells, three seeds in two link orders, with 30 paired blocks each. The GPU is
  one shared Tesla T4 with three seeds in one link order.
* The studies ran at different revisions and on different cores. Do not compare
  or multiply ratios from different sections.
* Each section times a kernel or an operator. None of these figures predicts the
  speed of a model or an application. The two whole-program measurements are
  marked.
* The linked pages give the range of per-cell intervals. Those intervals assume
  independent blocks, and several series drift.

## Comparisons of a square root or a quotient

`sqrt(x) < c` and `x/y > 1` have Boolean results that need neither operation.

* **Proved:** the [square-root rule](root.md) and the [quotient rules](divide.md)
  hold for every input word, including NaNs and both zeros. Generated IR
  expressions are checked in Lean. Alive2 proves [poison and undef](refinement.md)
  safe for the root fold, and for `x/y` against 1 and ½. Matching and code generation are not proved.
* **Baseline:** the same loop IR, vectorized by LLVM.

| Case | Baseline → candidate, ns per element | Ratio |
|---|---:|---:|
| `sqrt(x) < c`, literal, binary32, 2,048 | 0.0534–0.0536 → 0.0156–0.0169 | 3.166–3.416 |
| Same, 17 elements | 0.153–0.159 → 0.099–0.123 | 1.248–1.571 |
| Same, stream of 8,388,608 | 0.0626–0.0631 → 0.0605–0.0625 | 1.008–1.035 |
| `sqrt(x) < y`, binary32, 2,048 | 0.0545–0.0562 → 0.0271 | 2.003–2.056 |
| Same, 17 elements | 0.102–0.109 → 0.109 | 0.935–1.000 |
| Same, stream | 0.118–0.121 → 0.119–0.121 | 0.983–0.992 |
| `x/y > 1`, binary32, 2,048 | 0.0337–0.0340 → 0.0148–0.0149 | 2.260–2.291 |
| `x/y > 0.5`, binary32, 2,048 | 0.0337–0.0340 → 0.0174–0.0175 | 1.922–1.950 |
| Same, 257 pairs | 0.0335–0.0437 → 0.0283–0.0394 | 1.025–1.181 |
| Same, 7 pairs | 0.460–0.471 → 0.586–0.602 | 0.784–0.786 |
| Same, stream of 8,388,608 | 0.121–0.122 → 0.121–0.123 | 0.995–0.998 |
| `x/y > 0.3f` through binary64 | 0.0327–0.0332 → 0.0644–0.0654 | 0.506–0.508 |

`x/y > 1` was timed only at 2,048 pairs. See the [square-root](root.md#filter-throughput)
and [quotient](quotient-results.md) tables. A [second session](retime.md)
gave 3.000–3.009 for the literal and a loss of up to 2% when streamed. **Open:** the
binary64 refinement, a cost rule for short rows, and a safe lowering for
[possibly undefined BF16 inputs](compiler-audit.md#bf16-loads-that-llvm-flushes).

## Correct BF16 fused multiply-add

LLVM promotes this operation to binary32 and rounds twice. That is a wrong
answer, reported as [LLVM #131531](https://github.com/llvm/llvm-project/issues/131531).

* **Proved:** the [one-FMA rule](bfone.md) is correct for all input triples.
  Double rounding is wrong on 732,836,715,056 of 278,189,309,952,000 finite
  triples. A different one-FMA repair was already proposed in that issue.
* **Baseline:** this project's earlier exact pass. Stock LLVM is not a fair speed
  baseline because it returns other words.

| Case | Baseline → candidate, ns per element | Ratio |
|---|---:|---:|
| Packed pass (`as-if-bfpack`), 4,096 elements, against the earlier pass | 0.0725–0.0730 → 0.0455–0.0462 | 1.581–1.591 |
| Pass without packing (`as-if-bfone`), against the earlier pass | 0.0726–0.0729 → 0.0909–0.0912 | 0.798–0.801 |
| Packed pass, against the best handwritten kernel | 0.0407–0.0411 → 0.0459–0.0463 | 0.883–0.891 |
| Packed pass, stream of 16,777,216, against the earlier pass | 0.1767–0.1779 → 0.1664–0.1674 | 1.061–1.069 |
| Same, 17 elements | 0.248–0.252 → 0.294–0.298 | 0.838–0.849 |
| Same, 3 elements | 1.027–1.030 → 1.551–1.554 | 0.661–0.664 |

See the [measurements](bfone-results.md). **Open:** a one-lane vector loaded from
memory [stays wrong](compiler-audit.md#bf16-loads-that-llvm-flushes), and only
x86-64 lowering is tested.

## RMSNorm with the serial result

A parallel sum gives a candidate mean. A bound on the distance between summation
orders certifies that it narrows to the serial answer. Otherwise the row is
summed again in order.

* **Proved:** the [distance bound](ordered-mean.md#a-certificate-in-representable-steps)
  and the decision, for terms without NaNs.
* **Baseline:** stock Clang and the installed ggml operator both add serially, so
  both are weak. Eight rows added side by side is the best exact alternative.

| 400 calls from one decode step | Baseline → candidate, µs | Ratio |
|---|---:|---:|
| [Pass](ordered-llvm.md#results-and-controls), against 8-row tiles | 390.9–395.4 → 77.4–84.8 | 4.705–5.088 |
| Pass, against stock Clang | 478–484 → 77.4–84.8 | 5.706–6.212 |
| [Handwritten](ordered-mean.md#paired-results), against ggml | 457.6–460.5 → 76.7–82.6 | 5.569–5.987 |

| Pass on other shapes | Baseline → candidate, µs | Ratio |
|---|---:|---:|
| 128 rows of 2,304, against 8-row tiles | 32.0–32.2 → 21.5–21.7 | 1.471–1.488 |
| 128 rows of 32, against 8-row tiles | 0.451–0.457 → 0.532–0.535 | 0.846–0.856 |
| Every row needs the replay, against Clang | 16.05–16.09 → 17.40–17.44 | 0.923–0.924 |
| Every row needs the replay, against tiles | 3.01–3.02 → 17.40–17.42 | 0.173–0.174 |
| 40 MiB of input, against Clang | 5,041–5,049 → 2,273–2,317 | 2.173–2.220 |

**Open:** how often real rows need the replay beyond the captured steps, more
threads, and other CPUs. [Signed sums and dots](ordered-sums.md) have a similar
proof and no archived timing.

## Reciprocal of a rounded square root

`1.0f/sqrtf(x)` rounds twice. Keeping the square root and replacing the division
by an estimate and four FMAs preserves both roundings.

* **Proved:** the [correction](staged-root.md#a-sharp-seed-condition) for any
  estimate within a stated bound. The estimate instruction, the special cases and
  the pass are tested, not proved. All binary32 words matched on Zen 5.
* **Baseline:** native 512-bit operations with the same flags.

| Case | Baseline → candidate, ns per element | Ratio |
|---|---:|---:|
| Kernel, 4,096 hot inputs | 0.0818–0.0883 → 0.0659–0.0665 | 1.240–1.333 |
| [Pass](staged-root.md#late-llvm-lowering), against Clang | 0.0849–0.0960 → 0.0667–0.0693 | 1.246–1.384 |
| Pass, against GCC | 0.0821–0.0862 → 0.0666–0.0671 | 1.238–1.281 |
| Pass, 16 elements, against Clang | 0.094–0.105 → 0.094–0.117 | 0.889–0.999 |
| Pass, 16 elements, against GCC | 0.094 → 0.094–0.117 | 0.801–1.001 |
| Pass, stream of 16,777,216 | 0.185–0.187 → 0.185–0.187 | 0.996–1.002 |
| Pass, softened force | 0.119–0.121 → 0.142–0.143 | 0.843–0.854 |
| Pass, positive subnormals | 0.207 → 0.243–0.247 | 0.840–0.851 |
| Kernel, dependent chain | 0.291–0.292 → 0.444–0.445 | 0.655–0.656 |

The candidate time is steady and the baseline is not, so about 1.24 is the safe
figure. On the [T4](staged-root.md#sharing-the-estimate-on-a-physical-t4), a
version that keeps only the final word gave 1.202–1.206× on four chains
(0.249–0.257 → 0.207–0.213 ms). Maps and normalization stayed level, and the
planned version with three guards lost at 0.910–0.912×. **Open:** a cost model
that separates hot independent loops from every other case.

## Reciprocal square root rounded once

* **Proved:** binary64 square root and division followed by one narrowing is
  [correct for every positive finite input](direct-root.md#where-a-wider-calculation-is-safe),
  also as machine code under a stated MXCSR assumption. Shorter binary32
  corrections are proved for estimates within a bound.
* **Baseline:** widening to binary64, which is weak. This project's reduced
  kernel is stronger.

| Case | Baseline → candidate | Ratio |
|---|---:|---:|
| 16 lanes, hot, against widening | 0.2735–0.2762 → 0.0617–0.0621 ns | 4.428–4.490 |
| 16 lanes, hot, against the reduced kernel | 0.0598–0.0604 → 0.0636–0.0637 ns | 0.939–0.952 |
| 16 lanes, stream, against widening | 4.76–4.78 → 3.74–3.76 ms | 1.267–1.273 |
| 8 lanes, hot, against the reduced kernel | 0.166–0.167 → 0.143–0.144 ns | 1.153–1.159 |
| 8 lanes, all subnormal, against widening | 0.528–0.530 → 0.778–0.880 ns | 0.610–0.680 |
| T4 force, 40,960 particles, against CUDA | 11.552 → 9.488 ms | 1.244 |
| T4 force, 20,480 particles, against CUDA | 2.876 → 2.246 ms | 1.287 |

The 40,960-particle result is noisy. The ratio of medians is 1.218, and 13 of 90
blocks lost. T4 maps and normalization stayed level. A later
[conversion step](direct-root.md#avoid-subnormal-arithmetic-on-avx2) removes the
subnormal loss at 8 lanes. **Open:** a comparison with a binary64
estimate plus Newton refinement, and with the CUDA method restricted to normal
inputs.

## NVFP4 expert dots

The [kernels](inkling-dot.md#what-was-faster) keep the x86 summation order of
ggml bit for bit.

* **Proved:** the scale conversions and the numerical limits of splitting a fused
  update. The C kernels are tested against an integer reference.
* **Baseline:** the installed ggml row function, which is weak on this CPU. It
  uses 256-bit `vpmaddubsw` code without VNNI.

| Gate/up matrix, one thread | Reused, µs | Ratio | Streamed, µs | Ratio |
|---|---:|---:|---:|---:|
| Packed, 16 rows, against ggml | 175.9–176.3 → 48.0–48.6 | 3.620–3.675 | 180.0–180.9 → 55.3–55.9 | 3.230–3.256 |
| Packed, against this project's first raw kernel | 90.4–91.4 → 47.8–48.4 | 1.878–1.901 | 171.8–174.9 → 53.8–54.9 | 3.136–3.227 |
| Raw, grouped, GCC, against ggml | 176.7–177.4 → 73.2–73.8 | 2.401–2.416 | 179.1–179.5 → 149.7–150.2 | 1.195–1.200 |
| Raw, one row at a time, GCC, against ggml | 177.0–177.3 → 114.2–114.8 | 1.543–1.549 | 180.6–181.1 → 121.0–121.4 | 1.488–1.493 |
| Pack on every call, against ggml | 174.2–176.0 → 214.0–244.9 | 0.711–0.819 | not timed | |

Packed against the grouped raw kernel is about 1.5× on reused weights, from
separate pairings. The same grouping change loses under Clang, 0.975–0.980×.

A separate [byte-shuffle pass](byte-lookup.md) removes a mask in the packed loop.
It gave 1.038–1.052× (38.3–40.0 → 36.4–38.2 µs), but both arms were still
speeding up. After warm-up it is about 1.02–1.04×, with 1.004–1.007× on streams
and parity with intrinsics.

**Open:** a baseline that uses VNNI, more threads, and routing costs.

## Q4 weights interleaved for 16 dot products

* **Proved:** when a scaled integer dot can use [FMA without changing any
  score](q4-columns.md).
* **Baseline:** this project's own 512-bit packed row kernel. There is no archived
  comparison with the repacked kernels of llama.cpp.
* **Measured, whole forward passes of SmolLM2 on one core:** prefill of 41 tokens
  took 19.26–19.38 → 14.35–14.46 ms, 1.339–1.343×. Eight decode steps took
  12.69–12.76 → 12.54–12.64 ms, 1.005–1.017×, with 50 of 180 blocks lost. The
  layout gives the gain. Fusion was slightly slower than the layout alone on
  decode.

**Open:** the llama.cpp comparison, thread scaling, and other weights.

## Non-maximum suppression

* **Proved:** the [threshold arithmetic and the greedy scan](nms.md) return the
  same ordered list for every input. The dispatcher and compiled code are tested.
* **Baseline:** the torchvision operator, which is scalar. The
  [breakdown](nms-results.md#what-accounts-for-the-speedup) separates the causes.

| Case | Baseline → candidate | Ratio |
|---|---:|---:|
| Six calls per image, all changes | 533–672 → 39–48 µs | 13.537–13.964 |
| Vector scan alone | 540–672 → 80–93 µs | 6.743–7.267 |
| Threshold arithmetic alone, vector scan in both arms | 51.6–63.9 → 39.0–47.5 µs | 1.328–1.354 |
| Area guard fails late, 257 boxes | 44.8–44.9 → 48.3–48.4 µs | 0.925–0.929 |
| Whole Faster R-CNN | 2,590–3,408 → 2,587–3,406 ms | 1.0001–1.0008 |

A secondary reverse scan is faster than the planned one. The detector does not
get measurably faster.

## Vector exponential with correct rounding

The [kernels](vector-exp.md) return the correctly rounded binary32 value, or the
exact words of one glibc path.

* **Tested, not proved:** every binary32 word, against an MPFR reference.
* **Baseline:** glibc's vector binary64 `exp`, narrowed. It also returned the
  correct word on every input, so it is a fair control.
* **Measured:** 0.386–0.405 → 0.218–0.227 ns per value at 4,096 values,
  1.701–1.862×, and 1.577–1.644× on a stream. The four-lane kernel is level,
  0.980–1.057×.
* The 16-lane binary32 `expf` of glibc is faster, 0.140–0.145 ns, but not
  correctly rounded.

**Open:** a comparison with SLEEF, and a contract that lets a compiler choose the
function.

## Fewer reads in a greedy output layer

[Bounds](exact-head.md) let an exact greedy decoder skip rows. This cannot serve
an API that returns every score or samples.

* **Proved:** the bounds that allow a row to be discarded.
* **Measured on one T4, 151,936 × 4,096:** a byte scan took 2.51–2.52 ms for one
  query, against 3.23–3.28 ms for integer cuBLAS. For 16 queries the same scan
  took 39.43–39.46 ms against 4.36–4.41 ms, a loss of about nine times. See the
  [raw timings](../benchmarks/evidence/projection/t4.csv) and
  [replay](../benchmarks/projection.py). The time to pack the weights is not
  archived.

## Not timed

* [Omitting a log-sum](ordered-loss.md#exactly-when-can-the-sum-be-replaced-by-one)
  that always narrows to one. The hit rate and the cost of the test are unknown.
* [Small-angle sinπ](tiny-sinpi.md) with one multiply, up to a sharp cut.
* [Sparse probes of a summation order](projection-order.md#how-many-sparse-tests-does-a-fixed-tree-need)
  before a runtime shares one schedule between batch shapes.

## Ranked candidates

The order weighs the strength of the proof, the gain against the best baseline,
the losses, and the distance to an upstream patch. It is a judgement, not a
measurement.

| | Technique | Transfer target | Proved | Gain against the best baseline | Blocker |
|---:|---|---|---|---|---|
| 1 | Fold `sqrt(x) < c`, `x/y > 1` | LLVM, GCC | All input words | 3.000–3.416× over two sessions, 2.260–2.291× at 2,048 hot | Binary64 refinement, BF16 freeze lowering, cost rule for quotients |
| 2 | Correct BF16 FMA lowering | LLVM | All input triples | 0.883–0.891× of handwritten. The reason is correctness | An existing proposal, one-lane loads, other targets |
| 3 | Parallel RMSNorm, serial result | llama.cpp, LLVM | Decision, without NaNs | 4.705–5.088× over 8-row tiles. Short rows lose | One CPU, one thread, replay rate |
| 4 | NVFP4 packed and grouped dots | llama.cpp, SGLang | Scale arithmetic | 1.878–1.901× over a raw VNNI kernel | No VNNI baseline from ggml, packing cost |
| 5 | Reciprocal of a rounded root | LLVM, GCC, XLA | Correction, for a bounded estimate | About 1.24× hot. Stream level, force and short rows lose | Cost model, 256-bit targets untimed |
| 6 | Q4 column layout | llama.cpp, SGLang | Fusion guard | 1.339–1.343× over own kernel | No llama.cpp comparison |
| 7 | Directly rounded reciprocal root | Math libraries, Triton | All positive finite inputs | 0.939–0.952× at 16 lanes, 1.153–1.159× at 8. T4 force about 1.2× | Stronger baselines, estimate qualification |
| 8 | Vector exponential | Math libraries, XLA | Nothing. All words tested | 1.701–1.862× | No SLEEF comparison, no function contract |
| 9 | NMS threshold arithmetic | torchvision | Whole ordered list | 1.328–1.354× of 13.5×. Detector level | No gain in the detector |
| 10 | Masked shuffle to one permute | LLVM | Lane equality | About 1.02–1.04× | Small gain, unresolved drift |
| 11 | Greedy output bounds | SGLang | Discard rule | 1 query 2.51 against 3.23 ms. 16 queries lose | Loses when batched |
