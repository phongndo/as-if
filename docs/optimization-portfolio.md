# Optimization portfolio

What can a compiler or runtime stop computing without changing what its
caller observes? The order here reflects likely reach, confidence and
the cost of testing the next hypothesis. Speed ratios divide the time
of the stated baseline by the time of the candidate. A ratio below one
is a regression. The fastest method can depend on the shape, precision
and target. No entry establishes a global best implementation.

## 1. Keep both roundings in a reciprocal square root

* **Opportunity.** LLVM and GCC can encounter a vector division of one
  by a rounded square root in ordinary code. Graphics normalization
  also uses the result in multiple multiplies. Replacing this expression
  with a correctly rounded reciprocal square root [changes over 556
  million positive binary32 inputs](rsqrt-cr.md).
* **Work.** [Share an estimate](../kernels/x86_64/staged_root.h) between
  the two steps. Eliminate the vector square root and division on the
  fast path. Spend three multiplies and eight FMAs plus the estimate,
  range check and residual comparison. Input and output traffic stay
  the same. A slow lane can send all sixteen lanes to hardware.
* **Evidence.** The [sweep](../tests/cross/staged_root.c) on Zen 5
  covers the binary32 word space for the test layout. The [integer
  check](../tests/cross/staged_grid.py) addresses variation in estimate
  quality. The fast path assumes RN-even and gradual underflow. A compiler
  needs a target cost test and restrictions on floating-point effects.
  The [timing plan](../benchmarks/staged-plan.md) includes unrolled
  AVX-512 and compiler-generated baselines. Timings pending.

## 2. Eliminate divisions in decision code

* **Opportunity.** When only a comparison is observable, a compiler can
  preserve its Boolean without preserving the quotient. Single-use IR,
  FP environment, all special inputs and poison behavior matter.
* **Work.** A comparison with one can use sign and magnitude, removing
  division without widening. In a vectorized filter the number of
  bytes transferred can remain unchanged. An additional algebraic
  simplification need not improve throughput.
* **Evidence.** [Archived 9950X results](quotient-results.md) report
  2.260–2.291× for binary32 comparison with one over 2,048 pairs against
  optimized stock. The wide rule for `0.3f` gave 0.506–0.508×. For
  `x/(y-x) > 0.5f` retaining the subtraction beat the fused rule.
  These are historical measurements. [Plugin soundness](compiler-audit.md)
  and fresh application-level replication remain separate questions.
  Prefer power thresholds for automatic lowering trials.

## 3. Reduce reads for a greedy output layer

* **Opportunity.** Return the least-index exact BF16 dot maximizer and
  its exact score. [Bounds](exact-head.md) allow a runtime to discard
  rows without obtaining their exact scores. This cannot serve an API
  that returns every logit or samples from the full distribution.
* **Work.** For the 151,936 × 4,096 matrix, a byte scan reads
  622,329,856 bytes of codes versus 1,244,659,712 raw bytes per full
  read, before metadata, queries and scratch. Raw rows remain resident
  for refinement. Actual device traffic depends on caching and reuse.
* **Evidence.** The [paired T4 pilot](../benchmarks/projection-plan.md)
  processed 16 correlated Qwen3-8B queries. At one query the DP4A scan
  took 2.51–2.52 ms versus 3.23–3.28 ms for integer cuBLAS. At sixteen,
  integer cuBLAS took 4.36–4.41 ms versus 39.43–39.46 ms. Both use the
  same guard. See [raw timings](../benchmarks/evidence/projection/t4.csv)
  and [replay](../benchmarks/projection.py). Packing the weights on the
  host took 8.58 s. This is an exploratory shared-device comparison.
  Test lower storage widths, activation outliers and stronger dense
  alternatives before treating either implementation as competitive.

## 4. Make exact BF16 operations cheap enough for hot loops

The [paired LLVM lowering](bfone-results.md) removes one directed FMA
per element while sharing rearrangements across adjacent elements.
It retains BF16 array traffic. The archived 4,096-element comparison on
Zen 5 reports 1.5811–1.5905× over the earlier exact pass. A handwritten
two-FMA implementation with better packing won the unconditional warm
comparison. The [numerical specification](bfone.md) and code generation
failure make layout, subnormal handling and late lowering important
tests before considering wider use.

## Other decisions worth testing

* [Small-angle sinπ](tiny-sinpi.md) can replace polynomial evaluation
  with one sufficiently precise multiply and narrowing up to a sharp
  cut. Measure range-check overhead and the actual frequency of eligible
  lanes before proposing a vector-library fast path.
* [Reduction order](projection-order.md) constrains possible substitutions.
  Cheap tests of an assumed tree could let a runtime use a shared
  schedule for otherwise different batch shapes. The test cost must
  amortize and the fixed-tree assumptions must be justified.
