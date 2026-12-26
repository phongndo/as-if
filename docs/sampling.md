# Sampling on a finite grid

CLM-020a and CLM-020b concern the [CPU sampler](../kernels/x86_64/llm_sampling.h).
The [path study](sampling-paths.md) separates changes in sampled IDs
from changes in probability. For paged execution see the
[complete word comparisons](paged-attention.md). For replay see the
[run guide](running.md#finite-draw-replay).

## What the inherited checks establish

At `75a79f76`, `Sampling.lean` and `NucleusPhilox.lean` separately
implemented the same ten rounds. The latter proves injectivity of
the *full four-word counter output for a fixed key*. The original
`philox_batch_invariant` just filtered a list by constant true and
compared a request with itself. `sampleBatch_independent` is indexing
after `List.map`. Neither tests concurrent access. Truncating the first
word to 24 bits loses injectivity. A known-answer test does not specify
how a framework assigns a request to a counter.

The [shared counter model](../AsIf/Sampling/NucleusPhilox.lean)
now computes the state at arbitrary positions of two request schedules.
For one key, full states agree exactly when the request IDs and step
numbers agree. [Sampling](../AsIf/Optimizations/Sampling.lean) reuses
that definition. This covers neither C execution nor concurrent memory.

The integer ordering proofs require comparable scores. Integer prefix
lemmas don't establish the effects of rounded accumulation.
`sampleCDF_lt_length` proves an index bound. For example the integer
fallback on weights `[1,0]` at target 1 returns the zero-weight item.
The bound alone says nothing about positive mass.

Two historical claims need separate corrections.

* `topP_1ulp_drift_flip_counterexample` compares sums of supplied
  binary32 numbers. Adding `3ec00000` to `3f066667` reaches
  `3f666667`. Lowering the second operand to `3f066666` gives
  `3f666666`. At threshold `3f666667`, one word *above* binary32
  `0.9f`, the count rises from two to three. The first operand is
  smaller than the second. Reversing the addition preserves each
  rounded sum. No third score, positive selection measure or softmax
  is derived. The [two-logit example](#a-common-shift-can-remove-a-token)
  below generates a cutoff crossing from scores.
  The [native test](../tests/kernels/llm_sampling.c) has the same
  limitation and can skip real inference without weights.
* `top_p_one_ulp_flip_counterexample` uses **natural-number addition**
  on hexadecimal integers, even using `0x0ccccccc` for the other
  weights. This cannot attribute a change to a vendor exponential
  or establish a binary32 normalization result.

The historical hash table and speed ratios lack a paired timing
archive here. The native loop visits requests in reverse sequential
order. This tests a schedule change without simultaneous workers.
It cannot detect a concurrent allocator assigning one counter twice.

## Contract used for the new tests

Use finite binary32 input scores on the indicated fixtures,
round-to-nearest ties-to-even, gradual underflow, no implicit contraction
or reassociation and explicit FMA at the polynomial sites. Check the
score vector, probability words, token IDs and integer selection counts.
No claim covers exception flags, arbitrary nonfinite inputs or allocator
failure. For the model fixtures use the rounded constants for temperature
0.8, top-K 40, top-P 0.9 and min-P 0.05. The implementation applies
temperature, log2 conversion, nearest integer exponent by
`floorf(t+0.5f)`, a polynomial, per-tile scaling and tree summation,
and reciprocal multiplication. It sorts by decreasing probability then
increasing ID. It retains a min-P-filtered prefix until the rounded
cumulative sum reaches P or the list ends.

Let `N = 2^24`. For a retained total T and a prefix m the comparison is
`RN32((k/N) T) < m`. The uniform dyadic is exact. The multiplication
can round. For T = 6/8, m = 5/8, k = 13,981,013, the exact product is
below m but rounds to m. The branch is false. If m > 0 and m' is the
predecessor, the largest products that pass are below the midpoint
of m' and m, including equality exactly when m has odd encoding.
Compute the first failing k by integer division, clamp to N, and give
the last candidate all remaining draws.

[SamplingCDF](../AsIf/Optimizations/SamplingCDF.lean) proves the
cut, list decision and binary32 multiplication link in the arithmetic
model. [law.py](../tests/inference/law.py) reconstructs the cuts with
unbounded integers and checks them against a binary search using native
rounded products. The C adapter can also try every k in the production
[draw loop](../tests/inference/law.c). Equality here concerns this
algorithm. Normalizing the retained weights exactly changes the target.

## Equal frequencies, opposite decisions

**CLM-033.** A common BF16 query (1,1,1) and these two weight rows
suffice. Words are hexadecimal.

| ID | first | second | third |
|---:|---:|---:|---:|
| 0 | 30c0 | 30c0 | 3d77 |
| 1 | 3d77 | 30c0 | 3080 |

Write B = 247/4096 and δ = 2⁻³¹. The exact scores are B+6δ and B+5δ.
One binary32 ULP at B is 8δ. Left association produces (B+8δ,B)
and right association produces (B,B+8δ). Neither needs an addition
midpoint. The higher score is strictly higher on each path. Use
temperature 1, K = 2, P = 1, min-P = 0. The two probability words
are `3f000000` and `3effffff`, exchanged between schedules. Their
rounded total is one. Each rank receives exactly half the grid.
The ID at each rank is reversed.

Consequently the implemented uniform-grid laws have total variation
zero and every shared draw chooses different IDs. With exact
renormalization of these same two weights, TV would be
`1/(2^25−1)`. The grid and the order both matter. The result is a
realization of the elementary opposite-fair-coins example through
floating-point arithmetic. It is a synthetic projection, with no
claim about training, model frequency or default vendor sampling.

[SamplingPair](../AsIf/Optimizations/SamplingPair.lean) proves the
exact BF16 score gap, the projected scores, weights and normalization,
a pointwise flip including every modeled Philox draw, and a
measure-preserving permutation of the entire grid. The
[native test](../tests/inference/coupled.c) checks all N final branches
and 10,000 paired calls through the full C sampler. Clang 23.1.5 on a
Ryzen 9 9950X and Apple Clang 21 on M5 Pro passed. A finite prefix
of a seeded stream need not be balanced. The theorem does not prove
the C compiler or either executable.

## A common shift can remove a token

**CLM-035.** Take two logits with exact difference
`D = 1843165 / 2^20`. The ideal first probability is
`1/(1+exp(−D/T))`, independent of a common translation. For
T = 4/5 it lies strictly between 0.899999939197 and 0.899999939198.
For the exact stored T = 13421773/16777216 the corresponding bounds
are 0.899999936250 and 0.899999936251. Both round to `3f666665`,
one word below the actual P = `3f666666`. The runner uses a positive
rational Taylor sum with a geometric tail. Independently,
[SamplingShift](../AsIf/Optimizations/SamplingShift.lean) uses the
project's strict rounding cells for rational Euler sequences. The
interpretation of that limit as the analytic exponential is external.

| logit pair | probability 0 | probability 1 | retained | ID at seed 7 |
|---|---|---|---:|---:|
| `411c1fe5 41000008` | `3f666666` | `3dccccd7` | 1 | 0 |
| `411c1fe6 41000009` | `3f666665` | `3dccccd7` | 2 | 1 |

Both logits increase by 2⁻²⁰. Even the two rounded arguments to the
base-2 exponential have the same difference across the rows. The
smaller probability stays bit-identical. Yet the second token gains
1,677,723 of the N draws. The Lean result evaluates the polynomial,
scaling, padded sum, normalization and two-token filters, including
the cut and request 0 at step 0. Directly dividing the first weight
by the rounded sum restores `3f666665` on both. That fix fails eight
steps earlier in this binade. Moving `411c1fdd 41000000` up by one
word each crosses P even under direct division. The same study proves
this second crossing. It rules out attributing the phenomenon solely
to reciprocal multiplication.

### Exhaustive translation test

For any sign-magnitude binary format, measure a positive gap d in
subnormal units. Let j be the first code whose spacing does not divide
d. Choose the larger-magnitude operand a, reflecting and exchanging the
two operands if necessary so a is nonnegative. If d is below the value
at j, the exact pairs are precisely the codes satisfying

`d ≤ 2a` and `a < d + value(j)`.

Necessity follows because two large operands would both be multiples
of the forbidden spacing. For sufficiency, a smaller operand below
that boundary is a multiple of an earlier spacing and still fits.
[FixedGap](../AsIf/Float/FixedGap.lean) proves the equivalence, including
subnormals. Its more general `difference_iff` does not need the
small-gap condition. `SamplingShift.cover` and `dominant_codes` apply
it here. In real units the spacing at 16 is 2⁻¹⁹, twice the largest
power of two dividing D. Iterate positive magnitude codes
`[3f60fee8,418e0fef)`, reflect both ways, count the midpoint once
and both signed zeros at each intercept. This gives 73,015,823 ordered
finite binary32 pairs. Swapping token IDs is outside this census.

| How probability 0 is formed | P reached, only token 0 retained |
|---|---:|
| Multiply by rounded reciprocal of rounded sum | 28,850,443 |
| Divide by rounded sum | 26,657,523 |
| Round the exact ratio of the two already rounded weights | 15,912,719 |
| Round ideal two-way softmax | 0 |

The alternative normalizations help isolate error introduced
before normalization and at normalization. Each alternative tests
the first cutoff on the same sorted two-weight problem. The smaller
weight always clears min-P. The alternatives are diagnostic, with no
claim of equivalence to the specified operation order.

In production order the second ID has either zero draws or between
1,677,722 and 1,677,726. A maximum occurs at `412a1891 410df8b4`.
The two ID intervals are nested across translations, so the largest
possible TV and shared-draw disagreement both equal 1,677,726/N.
These are extrema over one selected exact difference. Counting
encodings gives no estimate of prevalence in inference.

The [C census](../tests/inference/translation.c) compared both
endpoints of each draw cut to the original branch and checked the
two-slot reduction against the production probability vector. On z
[MPFR 4.2.2](../tests/inference/translation_ref.c) generated inputs
independently by scanning signed multiples of 2⁻²⁴ and retaining only
representable pairs. It checked both probabilities, the division,
the exact-ratio decision and the grid cut for every pair. This
reference shares the specified coefficients and operation sequence.
The two physical CPUs reproduced the same [aggregate](../tests/inference/evidence/translations.txt).
The first four rows contain logits, scaled arguments, weights,
probabilities, direct first quotient, exact-ratio cutoff, nucleus size,
first cut and sampled ID. The census row gives the two range endpoints,
count, min/max probability-0 words, min/max positive token-1 counts,
one extremizer, then eight joint counts indexed by the three cutoff
bits in table order (first bit most significant). A matching histogram
alone does not establish per-pair equality across CPUs.

[The replay driver](../tests/inference/translation.py) runs the four
witnesses and three short ranges and checks the retained counts under
`make smol-translation`. Use `make translation-all` for a fresh C census
and `make translation-mpfr` for the independent enumeration.
