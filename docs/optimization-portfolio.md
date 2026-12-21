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
* **Work.** [Keep hardware square root](staged-root.md) and use a
  reciprocal estimate, four FMAs and one fixup. Alternatively share
  an inverse square root estimate with a residual bias to remove
  both operations. Same array traffic. For signed `1/x` alone, try
  a guarded replacement on alternate independent vectors.
* **Evidence.** The [sharp seed bound](staged-root.md#a-sharp-seed-condition)
  is proved in Lean. The checked routines matched every binary32 word on
  Zen 5 under RN-even and gradual underflow, ignoring FP status. In the
  [paired trials](staged-root.md#timing-and-limits) on 4,096 hot inputs,
  fixup reached 1.240–1.333× over native and shared bias 1.269–1.370×.
  The original shared increment regressed. Fixup ran at 0.655–0.656×
  in a dependent chain. Alternating native and guarded reciprocal on
  signed inputs reached 1.242–1.247× while all guarded ran at
  0.761–0.763×. An [opt-in LLVM pass](staged-root.md#late-llvm-lowering)
  reached 1.246–1.384× over Clang and 1.238–1.281× over GCC on hot
  inputs. Both subnormal and softened force cases regressed. Restrict
  automatic adoption until the cost model can separate them.
* **Gradual underflow.** [Convert twice the fraction as an integer](staged-root.md#removing-subnormal-inputs-to-square-root)
  and adjust the exponent or numerator. This avoids tiny FP inputs
  without more array traffic. On entirely subnormal inputs this gave
  2.419–2.423× over native square root alone, or 2.906–2.934× for
  both operations with reciprocal refinement. Against the first fixup
  on all-normal inputs the latter cost about 9% in time. Test realistic
  distributions before adding a compiler rule.
* **CUDA.** [Share one estimate and finish with three FMAs](staged-root.md#sharing-the-estimate-on-a-physical-t4).
  On the measured T4 this removed a second estimate without changing
  array traffic. Three guards cost more than they saved. Observing
  only the final word allowed one parity repair and reached 1.202–1.206×
  on four feedback chains over stock CUDA source. The all-word check
  passed. Streaming and 3D normalization stayed near parity. Standalone
  reciprocal regressed to 0.889–0.890×. Try a compute-heavy consumer
  before proposing a compiler change.

### When only the direct answer is required

* **Opportunity.** [Narrowing a binary64 square root and reciprocal](direct-root.md#where-a-wider-calculation-is-safe)
  is a recognizable source idiom with a proof of the final bits.
  A compiler must establish the input domain and that neither wider
  intermediate nor FP side effects are observed. Libraries can also
  specialize an explicitly requested correctly rounded direct root.
* **Work.** Replace the wider operations, or the CUDA intrinsic,
  with a single estimate and seven rounded FP32 operations. Remove
  normalization on known normal data. The six-operation correction
  needs a tighter seed or [device qualification](direct-root.md#qualify-a-fixed-estimate-function).
  Array traffic stays the same. No correction table is fetched per lane.
* **Evidence.** The [T4 force study](direct-root.md#tiled-force-calculation)
  observed 1.244× over `__frsqrt_rn` on the primary case, or 1.300×
  for the qualified sequence. The widened baseline lost badly.
  Streaming results were near parity. On [Zen 5](direct-root.md#cpu-performance-across-workloads)
  a hardware estimate, an FP32 refinement and the six-operation
  correction beat explicit serial widening by 4.43–4.49× on the
  16-lane hot map. The prior reduced FP32 kernel remained faster
  there. Unscaled AVX2 gained 15–16% over reduced on that map.
  The [conversion lift](direct-root.md#avoid-subnormal-arithmetic-on-avx2)
  removes one subnormal multiply per mixed vector with no extra
  array traffic. It reversed the all-subnormal AVX2 loss to widening
  and gave 1–3% over the prior wrapper on sparse inputs. Test the
  compiler substitution on optimized vector IR with exceptional
  lanes, multiple consumers and varying vector widths.

### Preserve an ordered mean while parallelizing a row

The [RMSNorm experiment](ordered-mean.md) retains both roundings in the
scale while removing most serial accumulation dependencies. Bound the
distance between any two nonnegative binary64 sums and test just two
narrowed endpoints. Success needs no extra memory pass. Failure rereads
the row. The paired Zen 5 results include real ggml calls, a fused
serial Clang loop, and 8-row and 16-row transposes. The
[short-row and midpoint losses](ordered-mean.md#paired-results) make
a dispatcher worth testing.

An [opt-in LLVM transformation](ordered-llvm.md) removes the same
dependency in unmodified C. On the first captured step, it matched
the hand guard within about 1% and ran 5.71–6.21× as fast as stock
Clang. With 16 ambiguous rows out of 128, the 8-row transposed loop
won. A shared reciprocal plus a check after the final scale eliminates
the two double divisions in the common per-row path. It only helped
consistently on deliberately constructed inputs. Test collecting
failed rows for an ordered tiled fallback. Keep the serial path for
sparse failures and rows that cannot be delayed safely.

### Preserve signed reductions through a narrowing conversion

A [signed guard](ordered-sums.md) replaces the serial binary64
dependency chain in plain sums and two dot-product contracts with
32 independent lanes. It adds an absolute sum, two endpoints and a
decision. Normal rows need no extra array reads. Binary32 terms allow
half-width magnitude accumulators. The Lean certificate permits a
shared rounded product instead of two hardware FMAs. Tests cover
Ryzen and M5 Pro CPUs. Early Zen 5 measurements against an ordinary
Clang loop favor wide captured rows and lose on a second pass.
Performance relative to the best competing layout remains unresolved.
The [automatic transformation](ordered-sums.md#automatic-versioning-in-llvm)
recognizes a sole narrowing observer. Compare transposed ordered lanes,
scalar fallbacks and both input product precisions. Both ordered passes
now [exclude x87](ordered-llvm.md#excess-precision-with-sse2-disabled).

### Omit an unobservable log-sum

The [two sharp bounds](ordered-loss.md#exactly-when-can-the-sum-be-replaced-by-one)
test whether one unit and bounded tails always narrow to one. A
log-softmax helper could keep the shifted logits and return +0
without computing the exponentials or logarithm. Compare against
the pinned ggml CPU helper, including the cost of testing the gap,
the stores, and failures on ordinary logits. For automatic use the
compiler would need a bound on the selected libm and a contract
excluding observable side effects. Speed and hit rates remain open.

### Vectorize exponential without changing the chosen answers

For the pinned glibc FMA path the baseline is the real scalar call.
For direct binary32 rounding, a stronger control than scalar CORE-MATH
on this CPU is widening to glibc vector double `exp` and narrowing.
The [eight-entry fit and host-compatible cubic](vector-exp.md)
amortize range reduction and use register permutations. The fit removes
a degree relative to four entries. Both kernels read and write one
array word per element. Neither removes those memory transfers.
[Measured pairs](vector-exp.md#measured-throughput) favor the eight-lane
kernels on Zen 5, with regressions in some four-lane comparisons.
An explicit math library binding could permit loop vectorization.
The dispatch counterexamples exclude unconditional substitution at
an arbitrary `expf` symbol. A stronger adoption test is the installed
ggml log-softmax operation including the sum and output stores.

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

## 3. Interleave Q4 weights for 16 independent dot products

* **Opportunity.** The packed SmolLM2 runtime can replace horizontal
  shuffles with broadcasts and allow one fewer FP operation per block
  when the rounded scale times the integer dot is already exact.
* **Evidence.** [Guard, proof and paired trials](q4-columns.md).
  On a single Zen 5 core the 41-token prefill was 1.339–1.343× faster
  than the packed row kernel at equal weight payload. The gain on
  eight-step decode was small and fusion hurt relative to using
  the new layout alone.
* **Adoption.** A runtime or graph compiler can check immutable weights
  when packing and dispatch on the activation scales and tile size.
  Generic FMA contraction is unsafe. Try smaller packed scales on
  decode. Cold-start, thread scaling and other weights remain open.

### Keep the selected NVFP4 reduction order

* **Opportunity.** The [Inkling kernels](inkling-dot.md) use raw
  weight bytes or interleave sixteen rows with the same payload.
  Convert scales together and reuse activation work. The row-only
  alternative keeps the ggml ABI. Two dead merge inputs can create
  a loop dependence even though the returned lanes never use them.
* **Evidence.** Against the installed ggml row loop on reused gate/up,
  the GCC interleaved row won by 1.54×, grouped raw matrix by 2.40×
  and the first packed Clang matrix by 3.62–3.68× on Zen 5. Packing
  on every call lost. The [byte pass](byte-lookup.md) removed sixteen
  masks per unrolled loop, with 1.038–1.052× over stock packed Clang
  and parity with hand-written intrinsics in a separate study.
* **Adoption.** Libraries could select a row or matrix entry by reuse
  and CPU features. Test with routing and scratch costs included.
  LLVM would need a target cost rule for the permute and a status
  contract for the merge change. Raw stream prefetch is unresolved.

## 4. Reduce reads for a greedy output layer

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

## 5. Make exact BF16 operations cheap enough for hot loops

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
