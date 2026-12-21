# Parallel RMSNorm with a serial result

An ordered binary64 sum can dominate the cost of normalizing binary32
rows. When only the narrowed mean is needed, a different sum often
gives enough information to recover exactly that mean. On one Zen 5
core the [guarded kernel](../kernels/square_mean.h) took **77–83 µs**
to replay the 400 RMSNorm calls in one Inkling 2 Mini decode step.
The installed llama.cpp CPU operator took 458–460 µs. Short rows and
ambiguous rounding expose substantial losses against other baselines.

[Contract and Apple traces](inkling-rms.md) · [Preregistered protocol](../benchmarks/mean-plan.md) ·
[Replay instructions](running.md#ordered-rmsnorm)

## Why the guard is needed

Take the three binary32 words `3f800000 3a5b6186 323504f4`. Square in
binary32, accumulate in binary64, divide by three in binary64 and cast
to binary32. The ordered mean is `3eaaaab3`. Moving the first word to
the end gives `3eaaaab2`. With epsilon `358637bd` the staged binary32
scales are `3fddb3bb` and `3fddb3bd`. An element equal to 1 exposes the
difference directly. [SquareMean.triplet and pair](../AsIf/Optimizations/SquareMean.lean)
establish this example and rule out a shorter permutation witness for
a nonempty row without NaNs. The discrepancy survives a much wider
accumulator because a sum can land exactly on the narrowing boundary.

For the implemented tree, put `1.0` at index 0, `3a00ff02` at index 1,
`323504f4` at index 33 and zeros elsewhere in a 2304-element row.
The first and second stripes combine the small terms before adding 1.
The tree sum is one binary64 step below the serial sum. Dividing and
narrowing gives `39e38e3c` in the tree and `39e38e3d` in order. The
[test panel](../tests/kernels/square_mean.py) checks this mechanism
at widths through 65,536. Its frequency in the panel says nothing
about natural inputs.

## A certificate in representable steps

Let `s` and `t` denote the two sum **words**, interpreted as unsigned
integers. For nonnegative terms, any two binary trees on the same
multiset of `n` values satisfy

```text
|s - t| ≤ n - 1.
```

This includes subnormals and counts +∞ as one step after the greatest
finite number. [OrderDistance.upper_distance](../AsIf/Optimizations/OrderDistance.lean)
even permits different multisets of equal length and equal exact grid
mass, where the grid assigns the infinity word a virtual next value.
All arithmetic additions round to nearest, ties to even. This is a
word-distance bound. Multiplying an error estimate by the spacing at
the larger result alone can lose a factor at a binade crossing.

To see why the smaller spacing suffices, assume `s < t` and let `u` be
the forward spacing at `s`. All nodes below `s` are at most `s`. In the
first tree the exact total exceeds the result by at most `(n−1)u/2`.
For the other direction measure the second tree in a grid with each
spacing capped at `u`. This change leaves the first result unchanged.
The [capped grid lemma](../AsIf/Optimizations/CappedGrid.lean) bounds
the increase at every join by `u/2` above the sum of the two capped
operands, including the join that overflows. The second capped result
is at most `(n−1)u/2` above the original exact total. Beyond `s` every
capped step costs exactly `u`. Combining the inequalities gives the
claimed distance. The [formal application](../AsIf/Optimizations/SquareMean.lean)
uses individually rounded squares, exact widening and a permutation
hypothesis on the speculative tree.

Given a speculative sum `t`, form `t−(n−1)` and `t+(n−1)` with unsigned
word arithmetic clamped to [+0,+∞]. Apply binary64 division by `n` and
nearest-even binary32 narrowing to both endpoints. [Monotonicity](../AsIf/Optimizations/OrderedMean.lean)
sandwiches the serial result. If both endpoints give the same word,
return it. Otherwise execute the serial recurrence. Signed inputs,
signed zeros, gradual underflow and infinite squares are allowed. Lean
requires `1 ≤ n ≤ 2^53` and excludes input NaNs. The C kernel uses
32-bit lengths, returns +0 for an empty row, and replays NaNs with
quiet NaNs compared by class. The caller supplies nearest-even rounding,
gradual underflow and masked exceptions. Flags and traps are unobserved.

## From the theorem to the measurements

The implementation reads complete stripes of 32 floats, accumulating
independently by column. Merge by halving the stride and append the
tail in order. The guard tests the two endpoints together with packed
binary64 division on x86. It removes the long serial dependency on
successful rows. The arithmetic count remains similar. There is no
scratch tensor or weight packing. When storing the output, go straight
from the input to the scaled output. A rejection adds a full read and
another reduction. Both the serial and tiled Clang controls use the
same single output pass.

* The [integer oracle](../tests/kernels/square_mean_ref.py) rounds after
  each specified operation. The [driver](../tests/kernels/square_mean.c)
  also returns intermediate sums, dispatch decisions, and in-place and
  disjoint outputs. The portable, AVX2 and AVX-512 paths matched under
  Clang 23.1.5. GCC 16.2.0 and an ASan/UBSan Clang build passed the
  AVX-512 suite. The checks include guard pages and malformed outputs.
* Every captured input was also tested against its own integer reference.
  The guard accepted all 3,328 observed rows from two successive steps
  on two Apple backends. This includes repeated rows. The CPU reference
  [differs on Metal](inkling-rms.md#captured-model-rows).
* The [paired CPU experiment](../benchmarks/mean.py) times single-worker
  operators on disjoint buffers. For the two captures it preserves call
  order, dimensions and values. It does not preserve the graph's buffer
  reuse. The operator ABI, source, physical captures, outputs and linked
  objects have distinct hashes. The pinned ggml library uses serial
  `vaddsd` after vector squares and widening. In the candidate the
  reduction uses `vaddpd`, with `vdivpd` for the endpoint test. Inspection
  and execution supply evidence for these binaries. The proof does not
  verify the compiler, the memory traversal or the machine instructions.

The archived build copied a read-only Nix header. Running the recipe a
second time could fail at that copy. The current recipe installs the same
digest-checked header with owner write permission. The evidence reader
reconstructs the original staging line before hashing the recipe. All
operator objects rebuilt with their recorded digests. The regression
also checks replacement of a stale read-only destination and rejection of
a changed header.

## Paired results

Ratios are baseline time divided by candidate time. Each range covers
the medians from three seeds and two link orders, without pooling
blocks. The last column is the range from the smallest lower to the
largest upper endpoint of the six separate 95% bootstrap intervals.
It is descriptive and has no joint confidence interpretation.

| Workload | Baseline | Ratio | Interval endpoints |
| --- | --- | ---: | ---: |
| d0, 400 CPU calls | Installed ggml | 5.569–5.987 | 5.469–5.995 |
| d0 | Clang serial | 5.683–6.179 | 5.638–6.233 |
| d0 | 8-row tiles | 4.760–5.112 | 4.739–5.118 |
| d1, 400 CPU calls | Installed ggml | 5.546–5.979 | 5.525–5.990 |
| d1 | 8-row tiles | 4.750–5.116 | 4.729–5.123 |
| One hot 2304-element row | Installed ggml | 8.170–8.358 | 8.162–8.362 |
| 128 × 32 | 8-row tiles | 0.805–0.822 | 0.803–0.824 |
| 128 × 128 | 8-row tiles | 1.209–1.220 | 1.206–1.222 |
| 128 × 2304 | Installed ggml | 5.913–6.089 | 5.709–6.294 |
| 128 × 2304 | 8-row tiles | 1.469–1.486 | 1.461–1.492 |
| 128 × 2304 | 16-row tiles | 1.477–1.480 | 1.457–1.500 |
| Misaligned 131 × 2309 | 8-row tiles | 1.447–1.459 | 1.433–1.487 |
| Forced replay 16 × 2304 | Installed ggml | 0.883–0.886 | 0.881–0.888 |
| Forced replay 16 × 2304 | 8-row tiles | 0.173–0.174 | 0.173–0.174 |
| 40 MiB input stream | Clang serial | 2.204–2.229 | 2.196–2.235 |

The [two](../benchmarks/evidence/mean.tar.gz)
[archives](../benchmarks/evidence/mean-alt.tar.gz) contain all
comparisons, raw block pairs, activity windows and text sizes. At
`27bd51757de67f5cc21679720302e1d6bd1ad63c`, the 9950X ran on core 14.
The primary ggml comparison took 457.61–460.49 µs per 400 calls against
76.74–82.61 µs for the guard. Reversing object order increased the spread
across seeds. The linked operator sizes were 798 bytes for serial and
2423 bytes for guarded. These are throughput observations on repeated
operator groups. No claim about token throughput, other CPUs or
multithreaded execution follows.

## Prior work and open questions

[Rump](https://www.tuhh.de/ti3/paper/rump/Ru11.pdf) bounds recursive
summation error with the unit in the first place. [Lange and Rump](https://www.tuhh.de/ti3/paper/rump/LaRu2017a.pdf)
analyze perturbations including arbitrary summation order. [Ahrens,
Nguyen and Demmel](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2015/EECS-2015-229.html)
study order-independent reproducible summation. [Ziv's refinement
method](https://research.ibm.com/publications/fast-evaluation-of-elementary-mathematical-functions-with-correctly-rounded-last-bit)
is a precedent for taking a quick answer when the final rounding is
settled. Here the target is the narrowed result of a particular
left-to-right calculation, even when it differs from rounding the exact
mathematical mean. The engineering result is supported on the stated
host. Priority for the rank bound and its application is unresolved.

A compiler could recognize a read-only ordered reduction whose only
use is the narrowed mean. It would need to establish safe speculative
loads, rounding, poison handling and unobserved status. A library can
choose tiles for very short rows and retain an ordered path for batches
with frequent rejected guards. Both decisions need separate measurement.
