# Does exponent normalization pay for itself on x86?

The [direct reciprocal root](../docs/direct-root.md) is a single
RN32 of the real value. Here we test whether a library or a compiler
could implement that contract faster on a Ryzen 9 9950X. This plan
precedes the local timings. No result from a different CPU or the
staged expression enters a speed ratio.

## Admission

Use nearest-even, masked exceptions, gradual underflow, no implicit
contraction, no fast math and no observable flags or errno. Every
timed reciprocal-root invocation has a positive finite operand.
Require identical output words including every component of a
normalized vector and every acceleration. Compare each path before
and during timing. Independently test the unscaled kernels and the
parallel widening formula on the full positive finite grid. Include
an integer check of both estimate and refinement hypotheses. Exercise
the mixed wrappers on exceptional inputs outside timing.

## Comparisons

Use the explicit vector implementation of binary64 square root
followed by binary64 division and final narrowing as the primary
baseline. Also test the scalar loop as optimized by Clang. Inspect
its generated vector width. A second vector baseline runs the
binary64 square root and reciprocal of the original input
independently and multiplies the two results before conversion.
This is inspired by [CORE-MATH at df4d068f](https://gitlab.inria.fr/core-math/core-math/-/blob/df4d068f2408344133a0963b08b80ef6b0752fd2/src/binary32/rsqrt/rsqrtf.c).
Under this contract we can omit the correction for directed rounding.
Time the original scalar function separately for context when that
source is available locally. Do not claim a vector algorithmic gain
from a scalar comparison.

The main candidate for width 16 is `asif_unscaled_positive16` with
a 14-bit estimate. Width 8 uses the 12-bit instruction, with the
domain restricted to normals for its direct positive path. Compare
against the preceding reduced implementations, including the shifted
correction for width 16. Compare the wrappers separately on mixed
positive inputs, where subnormal handling may be expensive. Include
the older `as_if_rsqrtf_cr_avx512` for the hot map when available.
All arms share inputs, traversal, output sizes and verification.

## Workloads

Use the existing `staged_timer.c` input generator, seeds 11, 29 and
47. Output size n refers to n single-precision results on the map.

* **Primary.** 4,096 ordinary positive inputs in a hot map. Width 16.
  Compare unscaled positive versus explicit serial widening. Require
  the same direction under both link orders before attributing a gain.
* Repeat at width 8. Include a wider exponent distribution and a
  16,777,216-input streaming test. Measure the cost of the exceptional
  wrapper on ordinary inputs and on 4,096 positive inputs containing
  about 1/1024 tiny values, then on a fully subnormal array.
* For a dependency test start 16 channels at 1, add each new group
  of 16 ordinary inputs to the previous results and take the direct
  reciprocal root. Return all channels. Use 4,096 inputs. The width
  8 test has two independent vector chains.
* Normalize 4,096 three-component vectors, using a left-associated
  sum of separately rounded squares. Form results by multiplication
  with the direct inverse root. Separately compute 1,024 all-pairs
  softened particle accelerations in increasing source order with
  the recurrence from [the T4 protocol](force-cuda-plan.md). Use
  the CPU generator with variant 5, including different particle
  positions and masses from that GPU study. Units are targets.
  Do not compare across platforms.

## Measurement and decision

Build one object per arm, with a separately compiled timer. Use
Clang 23 at `-O3 -ffp-contract=off -fno-fast-math -fno-lto
-fno-math-errno -fPIC`, `-mtune=znver5`, x86-64-v4 with preferred
width 512 and x86-64-v3 with preferred width 256. Inspect the emitted
loops and calls. Relink in reverse order and verify the different
layouts. Pin one physical core. Use the quiet-host checks, warmups,
calibration and output poisoning in [trial.py](trial.py).
Collect 30 randomized paired blocks per contrast, seed and layout.
Report time per unit and median within-block time ratios with paired
bootstrap intervals for the primary case. Never pool link orders as
independent replications. Report losses and instability across seeds,
layouts, working sets and dependent workloads. Include comparisons
against the fastest tested equivalent baseline before recommending
a substitution. This is a single-host screen. It does not qualify
other CPUs, compiler versions, performance counters or user workloads.

## Rejection and repeat protocol

The first [combined session](evidence/direct-x86.tar.gz) at
`174c066b` ran all four layouts in one invocation. It passed the live
`Session` checks and `record.py`. The stricter
[paired reader](paired_evidence.py) rejected the CPU counters.
The measured interval was 103,307,053,449 ns. CPUs 2 and 21 each
accounted for 10,322 ticks at 100 Hz, short by 87,053,449 ns. The
reader allows 80 ms either way. The measuring CPU recorded 10,329
ticks. No cause for the discrepancy was established. Exclude the whole
session from performance conclusions. Retain its original status field
to [test the stronger check](test_direct_x86_evidence.py).

For the repeat, preserve every comparison, input, arm, binary and
counter tolerance. Give each layout its own session, in the original
order, to reduce the interval over which discrepancies can accumulate.
Use the stricter counter check before recording success, then replay it
offline. If a session fails, retain the failure and repeat the entire
layout. Do not select blocks or use the direction of a timing result
as a filter. Treat the repeat as a follow-up with the initial performance
observations known.

## Follow-up on AVX2 subnormal operands

The all-subnormal input led to a testable hypothesis. Using a
subnormal in a floating multiply might explain the large slow path
cost. Repeat the map with the same scalar source and serial,
wrapped and unscaled functions as controls. Compare two exact
substitutions and isolate the contribution of the input conversion.

* **Integer conversion.** A positive subnormal has value u × 2⁻¹⁴⁹.
  Convert the signed integer 2u to binary32 and restore 75 exponent
  steps on the reciprocal root.
* **Subtraction.** Insert exponent 25 using an OR then subtract
  2⁻¹⁰², obtaining u × 2⁻¹²⁵. This gives the old stage exactly.
  Restore 12 steps in the output.

Keep the fast path, final arithmetic, lane selection and exceptional
results the same. Use identical compiler options, checks, seeds,
machine and layout protocol as the first study. Compare both against
the multiply and each other in each layout. Require a win over the
multiply in both layouts on the primary 4,096 all-subnormal case.
Include ordinary and sparsely mixed arrays to measure the impact on
more common workloads. Add an array with one subnormal per eight
values. Verify each result against an integer oracle and test all
2³² input words before attributing a speedup. Treat microarchitectural
causes as hypotheses unless established separately.
