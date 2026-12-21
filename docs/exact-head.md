# Which vocabulary rows can an exact decoder skip?

[Replay](running.md#exact-head-replay) · [Qwen3 trajectories](qwen.md) · [Kernel](../kernels/head.h)

## What can be recovered from rounded scores?

**CLM-032.** Suppose that products of nonnegative BF16 words are
formed exactly, added in column order with binary32 round-to-nearest
ties-to-even after each step starting from zero, then stored with the
same rule in BF16. The question is which row has the **largest real dot
product**. A strict BF16 lead can be misleading even when we also see
*every* binary32 accumulator state.

Use activation `(9/8, 1, 1)`, `M = 261/256` and `U = 2^-23`. The first
product is `M`, halfway between BF16 words `3f82` and `3f83`.
The entries in the second column of this table are BF16 hex words.

| Row | Weights | Exact excess over M, in U | Binary32 trace, excess in U | BF16 |
|---|---|---:|---|---|
| Low | `3f68 3280 3280` | 4/16 | 0, 0, 0 | `3f82` |
| Leader | `3f68 33c0 3200` | 13/16 | 0, 1, 1 | `3f83` |
| High | `3f68 3380 3380` | 16/16 | 0, 0, 0 | `3f82` |

Put the leader first and fill the other rows with Low. Changing any one
Low into High preserves every observation and makes that row the unique
exact winner. Any shortlist computed from the observations and guaranteed
to contain the exact winner must retain **every row** on this input. With
only two terms the first product is exact in this range, and the last
addition and store form a monotone map of the exact sum. Thus three is
minimal for a strict reversal. With ties the minimality argument no longer
applies. [Lean proof](../AsIf/Optimizations/HeadTrace.lean) including
the product domain and the quantifier over selectors.

### How much raw weight information is necessary?

Take `R ≥ 2` rows and `d ≥ 3` columns. The query, operation order and
all partial sums are free. Charge one probe for an individual raw weight.
The algorithm can adapt the next probe to all its observations. It has no
other weight information, such as a precomputed index. In this model,
**the worst case requires exactly R(d−1) probes** for a deterministic
algorithm that must always return an exact maximizer.

Use these inputs. Repeat the last column as often as needed, including
zero times for width three.

| BF16 | 0 | 1 | 2 | 3 onward |
|---|---|---|---|---|
| Query | `3f90` | `3f80` | `3f8a` | `3f80` |
| Row 0 | `3f68` | `3383` | `3080` | `3300` |
| All others | `3f68` | `3300` | `3300` | `3300` |

After column 1 the leader stays at `M+U` and every challenger stays
at `M`. In units of `U/16384`, columns 1 and 2 contribute `8384+138`
and `4096+4416` respectively. The exact margin is just 10 such units.
The following **single-bit** changes all reverse the decision and keep
the entire rounded trace, including the strict BF16 lead.

* In any challenger, set any one of the seven fraction bits of any
  weight past the first. The increase is at least 32 units and the
  perturbed term still lies strictly below half a binary32 ULP.
* In row zero clear bit 0 of column 1, bit 7 of column 2, or bit 8 of
  any later column, counting from the least significant bit. These
  lower the exact score by 64, 69 or 3072 units respectively. No
  challenger tied row zero before the change. Afterwards row zero
  loses to all of them.

Any omitted probe permits a change with identical answers along the
entire adaptive path, so the algorithm would fail on one of two inputs.
This also forces all seven individual fraction bits of every challenger
tail weight in a bit-probe model. Conversely, the first observed product
is exact, so it and the remaining weights suffice to recover every score.
[Lean](../AsIf/Optimizations/HeadAccess.lean) defines the decision tree,
proves that equal answers on the queried path imply equal results,
and checks the individual XOR changes, identical traces, score changes
and recovery. The sufficient reconstruction theorem fixes the displayed
query. The same argument applies to any query with an exact first product.
Even arbitrary tie handling cannot avoid this lower bound.

[Physical check](../tests/inference/qwen/trace3.py) at `ad7ec0f6` on
a Ryzen 9 9950X and an Apple M5 Pro. For three rows we observed all
three possible unique winners with the first table's common trace.
For the second table we checked each distinct local transition
(24 changes). Later columns replay from the same two-term prefix.
The [driver](../tests/inference/qwen/trace3.c) reads the words at runtime.
Disassembly showed scalar `vmulss` and `vaddss` on x86 and `fmul`
and `fadd` on Apple. BF16 storage uses integer rounding. The general
width and adaptive conclusions come from the proof.

This is a worst-case information bound. It does not measure latency,
cache traffic, probability of an ambiguous case, or the behavior of a
matrix library using a different reduction. A kernel that sees the
products or builds its own summaries has extra information. In fact,
the following experiment relies on precisely that distinction.

## An exact decision with precomputed weight summaries

**CLM-031.** Given one BF16 activation vector and a nonempty BF16
weight matrix, return the least row index maximizing the exact dot
product and its exact score. The [C implementation](../kernels/head.h)
accepts widths 1 through 4096, finite weights of magnitude at most 1
and finite activations of magnitude at most 128, all multiples of
`2^-48`. It maps either zero sign to integer zero and rejects off-grid,
over-limit and nonfinite words. Handle rejection before using any output.
No bias, temperature, normalization or sampling is part of this contract.
An exact decision can differ from ordinary framework inference even
on a fixed hidden state.

Work in integer units of `2^-48` per input and `2^-96` per score.
Pack each weight row `w` into signed bytes `u` and a positive integer
scale `s`. Map `x` to signed 16-bit codes `v` with integer scale `t`.
The heuristic divides each peak magnitude by 128 or 32768, rounds
the scale up to at least one, rounds codes to nearest with halfway
magnitudes rounded up and clips to `[-128,127]` or `[-32767,32767]`.
Any reconstruction works if its actual errors and arithmetic ranges
are accounted for. Write `N(z) = ceil(sqrt(z·z))`.

```text
center = s t (u·v)
w·x − center = (w − su)·x + su·(x − tv)
radius = N(w − su) N(x) + N(su) N(x − tv)
```

Cauchy–Schwarz bounds the absolute error by this integer radius.
The packed weights occupy an **additional** byte per element plus three
64-bit integers per row. The original weights remain available for
refinement. Find a maximal center, score that seed exactly, then scan
the upper endpoints. Refine a row if it could beat the incumbent,
including equality when its index is lower. Update from exact scores
only. In the worst case every row can require exact evaluation.

| Link | Evidence and boundary |
|---|---|
| Residual to interval | [HeadBound](../AsIf/Optimizations/HeadBound.lean) proves the integer norm bound and enclosure directly. |
| Interval to exact decision | [HeadSelect](../AsIf/Optimizations/HeadSelect.lean) proves tie-aware selection for a legal seed. [HeadWord](../AsIf/Optimizations/HeadWord.lean) relates accepted raw fields and loaded integers to the BF16 values. |
| Finite arithmetic | [HeadRange](../AsIf/Optimizations/HeadRange.lean) bounds the search for the norm ceiling, sums of squares by `2^124`, signed interval endpoints by `2^118` and partial dot products given the dimension, peak and code bounds. |
| Code | A full AVX-512 lane covers at most 256 products of magnitude below `2^22`. Clang 23.1.5 emitted `vpmovsxbw` and `vpdpwssd` on the 9950X. Widening is required before horizontal reduction. A full dot can exceed signed 32-bit range. |
| Remaining trust | The loop, SIMD lane map, memory layout, compiler and instruction semantics have no end-to-end proof. The caller supplies valid, separate buffers, immutable correctly paired raw and packed rows and the same width throughout. Binary driver outputs are little-endian. Discard even a plausible prefix on a nonzero exit. |

### Measured pruning on saved states

At `889cbc34`, [16 hidden states](../tests/inference/qwen/evidence/paths.txt)
from two prompts and several execution paths through Qwen3-8B used the
same `151936 × 4096` output matrix. These are correlated observations.
Some of these states informed the choice of precision. There is no
held-out performance estimate here.

* The [record](../tests/inference/qwen/evidence/screen.txt) lists the
  seed, winner, reported exact visits including the seed and score.
  Across the 16 decisions the search used 66 exact row evaluations,
  ranging from one to nine per decision. The seed was wrong once.
  For `sequence-sdpa-2` the guard corrected 1124 to 7436 after four
  exact evaluations. Skipping refinement would change the token.
* All 2,430,976 intervals contained the corresponding independent
  [full exact sums](../tests/inference/qwen/readout.c). The checker
  recomputes the winners, winning scores and implied visit counts.
  It does not instrument actual row loads. The implementations use
  different integer representations but share the source tensor and
  saved hidden states. Both CPU paths agreed with scalar controls.
* The 9950X and M5 Pro produced identical 77,791,872-byte interval
  and result streams by direct file comparison, SHA-256
  `1cf2b44d31e5590d80e574e9d8f85c8951c17bfac0c664062b9e88783215fbde`.
  The shared 131,092-byte query frame had SHA-256
  `7d293fd0794aa39ef340e36c6468ac39dfd1c0b340cb45d009a4db7e2f7fcea9`.
  The initial Mac checksum comparison stopped on a mistyped expected
  value. Both machines passed against the [pinned
  manifest](../tests/inference/qwen/models.json) before comparison.

These are exact checks of the saved projections. They do not show that
the full models produced the same states independently on each host,
or that the packed approach is faster than another exact decision rule.

### Prior work and novelty

[Guo et al.](https://proceedings.mlr.press/v51/guo16a.html) studied
quantization for inner-product retrieval.
[FEXIPRO](https://lihui.info/doc/SIGMOD17.pdf) already prunes by
integer bounds and refines exact candidates. This is a known approach.
Here the certificate uses the measured residual norms of two
different code widths, and the target is a tie-specified maximum of
exact BF16 dots. [MAXIMUS and blocked matrix
multiplication](https://people.eecs.berkeley.edu/~matei/papers/2019/icde_optimizing_mips.pdf)
give an important counterargument to a performance claim based on
pruning alone. A faster dense scan can win.
[BanditMIPS](https://arxiv.org/abs/2212.07551) uses adaptive sampling
with a probability of error. The probe theorem above asks for correctness
on every input with free rounded traces.
[Certunda](https://arxiv.org/html/2612.12468v1) studies reproducible
rounding across model operations, which would place a rounding boundary
before choosing from stored logits. [FlashSampling](https://arxiv.org/html/2603.15854v1)
targets sampling from a distribution. A certificate for a single greedy
choice cannot establish that distribution. Priority for the particular
lower bound and engineering choices remains unresolved.

## When the first tests let a wrong answer through

At `e34a2cc4`, changing either tie comparison in `head_choose` to a
strict score-only test passed the synthetic checks. Recompile just the
native kernel after replacing `!head_better(upper[i], i, best, winner)`
with `upper[i] <= best`, or separately `head_better(score, i, best, winner)`
with `score > best`. In both variants, use the following BF16 input.

| Row | First weight | Second weight |
|---|---:|---:|
| 0 | `3f00` | `0000` |
| 1 | `3f00` | `3f80` |

With input (`3f80`, `0000`) both exact scores are 1/2. The estimate
prefers row 1, while the upper endpoint for row 0 equals the exact score
of row 1. The unmodified path visits both and chooses 0. The first
mutation skips row 0. The second visits it but keeps 1. These are
deliberately injected failures. The original comparison is correct.

Another surviving mutation replaces the `0x3f80` limit of `head_pack`
by `0x4300`. With a zero activation and weight rows 0 and `3f81`, the
invalid second weight can evade later checks because the scorer never
needs its exact dot. Contract rejection belongs at packing time.

The revised [checker](../tests/inference/qwen/screen.py) exercises both
paths, decodes every BF16 word in both positions against exact binary64
scaling of the embedded FP32 bits and compares the root operation with
Python's integer square root around perfect squares. It reconstructs
centers and radii with unbounded integers on the small synthetic cases
and one query per larger width. In a repeat mutation run all three
changes failed, as did setting both implementations' radii to a constant
`2^117` which preserves containment but defeats pruning. An ASan and
UBSan build on z passed the extended synthetic suite. None of those
mutations is in the production path.
