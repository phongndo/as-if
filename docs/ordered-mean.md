# Parallel RMSNorm with a serial result

When a caller tests the mean against a threshold, it may need less than
the mean word. See [the decision table](observed-mean.md) for the separate
proof and its refusal cases.

An ordered binary64 sum can dominate the cost of normalizing binary32
rows. When only the narrowed mean is needed, a different sum often
gives enough information to recover exactly that mean. On one Zen 5
core the [guarded kernel](../kernels/square_mean.h) took **77–83 µs**
to replay the 400 RMSNorm calls in one Inkling 2 Mini decode step.
The installed llama.cpp CPU operator, which adds serially, took 458–460 µs.
Against the best exact alternative, eight rows added side by side, the ratio
is 4.760–5.112. Matrices of 128 × 32 and rows that need the serial replay
lose.

[Contract and Apple traces](inkling-rms.md) · [Protocol](../benchmarks/mean-plan.md) ·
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
claimed distance. Within one binade the bound already follows from
[Rump, Lemmas 1–2](https://www.tuhh.de/ti3/paper/rump/Ru14c.pdf). The capped
grid is what extends it across binades and to overflow. The
[formal application](../AsIf/Optimizations/SquareMean.lean)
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

## Paired results

Ratios are baseline time divided by candidate time. Each range covers
the medians from three seeds and two link orders, without pooling
blocks. The last column gives the outer limits of the six separate
bootstrap intervals. They have no joint coverage.

| Workload | Baseline | Ratio | Range of per-cell intervals |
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

The [primary](../benchmarks/evidence/mean.tar.gz) and
[reversed](../benchmarks/evidence/mean-alt.tar.gz) layouts contain all
comparisons, raw block pairs, activity windows and text sizes. Forced
replay is the adverse control. When every row needs the original sum,
the tiled method avoids the failed speculative pass. At
`27bd51757de67f5cc21679720302e1d6bd1ad63c`, the 9950X ran on core 14.
The primary ggml comparison took 457.61–460.49 µs per 400 calls against
76.74–82.61 µs for the guard. Reversing object order increased the spread
across seeds. The linked operator sizes were 798 bytes for serial and
2423 bytes for guarded. These results cover repeated operator groups on one
core. Token throughput, other CPUs and multithreaded execution were not
measured.

## Prior work and open questions

* **Distance between orders.** [Rump, Lemma 2](https://www.tuhh.de/ti3/paper/rump/Ru14c.pdf)
  bounds a sum of nonnegative terms in any order by
  `S ≤ Ŝ + (k−1)·u·ufp(Ŝ)`. With Lemma 1 this gives `n − 1` steps when both
  results lie in one binade. The argument across binades was not found. See
  also [Rump on recursive summation](https://www.tuhh.de/ti3/paper/rump/Ru11.pdf)
  and [Lange and Rump](https://www.tuhh.de/ti3/paper/rump/LaRu2017a.pdf).
* **Matching the serial answer.** [Kapre and DeHon](https://nachiket.github.io/publications/fp-accum_arith-2007.pdf)
  already parallelize accumulation while obtaining the result of the
  sequential specification.
* **Checking at run time.** [CertiSum](https://arxiv.org/abs/2611.21584)
  certifies native sums from an absolute-value bound and repairs failures.
  It certifies exactness, not equality with a rounded serial sum.
  [Ziv's method](https://research.ibm.com/publications/fast-evaluation-of-elementary-mathematical-functions-with-correctly-rounded-last-bit)
  takes a quick answer when the final rounding is settled.
* **Order-independent sums.** [Ahrens, Nguyen and Demmel](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2015/EECS-2015-229.html)
  make every order give the same sum. That sum can differ from the serial one.

Here the target is the narrowed result of one left-to-right calculation, even
where it differs from rounding the exact mean. That combination was not
found. Its priority and that of the bound across binades are unresolved.

An [opt-in compiler pass](ordered-llvm.md) recognizes a restricted form of
this loop. Choosing between row tiling and a speculative reduction in one
kernel is open.
