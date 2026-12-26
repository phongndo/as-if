# Parallel reductions with the result of a serial sum

[Run the checks](running.md#ordered-signed-reductions) ·
[Kernel](../kernels/ordered_sum.h) ·
[Proof of the decision](../AsIf/Optimizations/SignedFinite.lean) ·
[Integer oracle](../tests/kernels/ordered_sum_ref.py)

Consider a loop accumulating in double and returning a float. The
conversion discards enough information that a parallel computation can
often certify what the serial loop would return. The certificate is
specific to the conversion. A caller observing the double accumulator
itself can distinguish the computations.

The bound is proved in Lean and the kernels are tested on x86 and Apple
silicon. **No timing is archived for these signed kernels.** The measured
[RMSNorm kernel](ordered-mean.md) uses a different, nonnegative bound.

## Which loop?

Start at binary64 positive zero and round after every addition, in
increasing index order. Narrow the last sum to binary32. Each entry
point takes binary32 arrays and a 32-bit unsigned count.

| Function | Summand |
|---|---|
| `as_if_ordered_sum` | Widen the input exactly |
| `as_if_ordered_dot` | Multiply in binary32 and widen the rounded product |
| `as_if_ordered_dot_wide` | Widen both factors, then multiply in binary64 |

The last multiplication is exact for finite factors. The product of
two 24-bit significands has at most 48 bits and the entire exponent
range fits. For the middle row, even finite factors can yield infinity.
For example two copies of the smallest binary32 subnormal times 1/2
give zero with rounded products and one subnormal unit with widened
products. The reference is also different from a single rounding of
the exact mathematical sum.

Require nearest, ties to even and gradual underflow in both formats.
Traps are masked. The observable is the returned word including the
sign of zero, with NaNs compared by quiet NaN class. Flag changes,
errno, intermediate values and repeat reads are unobserved. Each array
must be ordinary, readable and immutable for the call. Inputs may
alias. Empty rows return positive zero without loads.

## What can go wrong?

Even exact widening leaves a rounding at each addition. For example
`[2^67, 1, -2^67]` gives zero serially and one when the first and last
terms cancel before adding the middle term. Padding the row to 32
with zeros puts the two large terms in the same half of the final
horizontal add in this kernel. The opposite discrepancy occurs on
`[2^67, -2^67, 1]`. Using factors of one makes both examples apply to
both dots. The [row tests](../tests/kernels/ordered_sum.py) also
exercise loss of a low part at the midpoint between adjacent floats
without catastrophic cancellation.

## A bound from a third reduction

Let `V(i)` be the value of a nonnegative word in units of its format's
least subnormal. Put `s(i) = V(i+1) − V(i)`, `m = 2^(p−1)` for
precision `p` and `d = n−1` for a nonempty list. Let `a` and `b` be
the values computed by two binary trees over the same finite signed
terms, and `u` the nonnegative word returned by **any** third tree over
their absolute values. The trees can permute occurrences independently
and include extra positive zero leaves. The sum of the magnitudes can
also be replaced by a representable upper bound on their exact sum.

If `u+d` is a finite word, both signed trees are finite and

```text
|a − b| ≤ R(u,d) = V(u+d) − V(u).
```

The notation `u+d` means integer addition to a word. In particular,
the gap at the starting word need not stay constant. The same proof
bounds **twice** the error of one tree from the exact sum by `R`.

1. For any sublist of `k` terms the exact magnitude sum is bounded
   by `V(u) + (k−1) s(u)/2` for `k ≥ 1`. Induct through the magnitude
   tree. When only one child contributes, the parent is no smaller
   than the child. When both contribute, allow half the local spacing
   for that join. This is
   [`OrderDistance.Sum.submass`](../AsIf/Optimizations/OrderDistance.lean).
2. At a signed join with `d` nontrivial additions including that join,
   the two child error budgets add to at most `R(u,d−1)/2`, since the
   spacings are nondecreasing. Combining this with step 1 bounds the
   unrounded signed result in absolute value by `V(u+d)`. Rounding
   costs at most half the **preceding** gap at that endpoint. Zero
   padding adds no numerical error. See
   [`SignedDistance.enclosure` and `distance`](../AsIf/Optimizations/SignedDistance.lean).
3. For normal `u` and `d ≤ m`, the grid doubles in value over the next
   `m` steps. Its nondecreasing gaps imply `m R(u,d) ≤ d V(u)`.
   Moreover `R` itself is representable by Sterbenz's lemma. These are
   [`Grid.rise_relative` and `rise_exact`](../AsIf/Float/GridRise.lean).
   No floating-point evaluation of the bound was assumed exact.

The one-tree relative bound is attained by 1 followed by copies
of `2^−53` in binary64, rounded serially in both trees. The bound
for the difference between two signed trees need not be sharp.
In a five-exponent-bit, two-significand-bit example, 1 and 504
copies of 1/4 give 1 and 256 in two orders. The gap of 255 exceeds
504 times the initial spacing of 1/2. This refutes a proposed
unrestricted shortcut. It leaves open a stronger bound for short
lists. See `Witness.equality`, `absorbed` and `crossing` in the
[signed proof](../AsIf/Optimizations/SignedDistance.lean).

## Putting the bound into code

Fold stripes into 32 lanes, add corresponding halves at distances
16, 8, 4, 2 and 1, then append the tail in order. The
[traversal proof](../AsIf/Optimizations/Striped.lean) accounts for
each occurrence. Run the signed tree in binary64 and accumulate
magnitudes alongside it.

* For widened products use binary64 magnitudes. Require a normal
  finite result `U` with at least `d` finite steps above it. Set
  `C = d · 2^−52`.
* For the other two loops, accumulate magnitudes in binary32 and
  require a normal finite result `U`. In real units the exact sum of
  the magnitudes is at most `(1 + d · 2^−24) U` by step 1. This
  inflated norm is exactly representable in binary64 for `d < 2^26`.
  A 24-bit significand times `2^24+d` has at most 51 bits.
  Instead of materializing this norm, use
  `C = d (2^24+d) · 2^−76`. The integer product fits below `2^53`.
  [`SignedMixed.prepare`](../AsIf/Optimizations/SignedMixed.lean)
  includes the scale conversion, range and representability arguments.

Write `A` for the speculative sum. Compute `A − C U` and `A + C U`
with binary64 arithmetic and narrow each to binary32. A fused operation
can be used on either side. A separately rounded product also suffices
because it cannot round below the representable lower bound `R` in
step 3. The unrounded endpoints therefore enclose the serial binary64
value. Binary64 rounding is monotone and fixes the serial value.
Narrowing is monotone too. If the narrowed endpoints agree and are
nonzero, either endpoint and the narrowing of `A` give the required
word. Otherwise replay the original loop. This includes rejection
of zero to avoid sign ambiguity. The kernel also falls back for lengths
below 32 or outside the selected guard's range.

[`SignedGuard.Certificate.agree`](../AsIf/Optimizations/SignedGuard.lean)
covers all four choices of contraction. The numerical theorem constrains
the signed calculation only on finite terms. [`SignedFinite.certified`](../AsIf/Optimizations/SignedFinite.lean)
shows that no exceptional term can survive a successful magnitude
check if NaNs propagate to exceptional words. The modeled x86 NaN
rules satisfy this condition. A zero placeholder for a NaN word would
erase a signaling NaN in `0 + NaN` and allow a subsequent 1 to pass
the finite check. The proof keeps the original call opaque on rejected
exceptional inputs.

## Two ways a guard can mislead

**An error bound without a representable intermediate bound.**
Take binary64 words `A = 4b37400000000018`, `U = 4e28000000000018`,
`B = 47e8000000000000`, and `C = 31 · 2^−52`. The exact product is
`A − B`. It rounds down by `2^126` so that the split lower endpoint
is `2^128`. Both split endpoints narrow to infinity, although `B`
narrows to `7f400000`. This tuple violates the stronger grid bound
and cannot be the two reductions and their companion. See
`SignedGuard.Witness.rounded_overflow`, which uses the kernel coefficient.

**A test that counts only successful checks.** Four 32-element rows
have exact products and exact partial sums. For the first two, only
the fused guard accepts. For the other two the split guard accepts
and the fused guard declines. The total hit count is unchanged.
For the first row `A = 3ff0000010000022` and `U = 3ff14a5294a5294a`.
In units of `2^−52` the radius is `33.5 − 10 · 2^−52`. Rounding
the product first makes it exactly 33.5, then the subtraction rounds
to the narrowing midpoint. The fused result lies one binary64 step
higher. `SignedGuard.Witness.decision` and the [four inputs](../tests/kernels/ordered_sum.py)
retain both directions.

## Replication and limits

At `f2aa3087` the [tests](running.md#ordered-signed-reductions)
replay 1,542 rows and 1,701 direct guard probes. Probes can
deliberately supply tuples no row can realize. The tests compare
serial and speculative sums, the rounded magnitude, the decision,
the candidate when accepted and the public result. Forcing the
speculative answer changes 72 sums, 72 narrow dots and 74 wide dots
in this adversarial panel. These counts say nothing about deployment
frequencies. Inputs end at guard pages. The [fault tests](../tests/kernels/ordered_sum_faults.py)
compile substitutions and require a successful control, intact framing
and a numerical mismatch for each fault.

* On a Ryzen 9 9950X, Clang 23.1.5 passed the default target, AVX2,
  AVX-512, both asymmetric contractions and an ASan/UBSan build. GCC
  16.2.0 passed the AVX-512 driver. The AVX paths are compile-time
  choices. ISA support is the caller's responsibility.
* On an Apple M4 Max CPU, Apple Clang 21.0.0
  (`clang-2100.5.3.3`, `arm64-apple-darwin27.2.0`) passed both
  homogeneous policies with the current sources. The split binary has no
  fused instruction and the fused one has four `fmadd` and four `fmsub`.
  Both runs gave the trace hashes that [portable CI](../tools/ci.py) pins
  for x86-64. The [log](../tests/kernels/signed_arm.txt) is tracked
  and [checked](../tests/kernels/signed_record.py) with each
  `make signed-portable`. A previous reader could accept a changed
  `fmsub` count or a stale source hash followed by the correct one.
  Regression edits now challenge both counts, duplicate entries,
  missing mutation results and the two exit records. This checks
  the transcript against the source and expected observations. It
  cannot inspect the archived machine code or rerun the Apple CPU.
  An earlier run on an M5 Pro has no log.
* These are physical CPU observations. The Lean proofs concern the
  numerical instruction model and lists of summands. C product formation,
  the caller's floating-point environment, allocation, bounds, code
  generation, ABI and the executed machine bytes are outside that
  theorem. Passing a trace only establishes agreement on those tests.

## Automatic versioning in LLVM

[OrderedSum.cpp](../llvm/OrderedSum.cpp) runs before the vectorizer
when explicitly loaded at `-O3`. It looks for a rotated single-block
loop with an index starting at zero, a sum starting at positive zero
and a unique live result immediately narrowed to float. One or two
ordinary contiguous input streams supply the terms. In the two-input
case the multiplication may appear before or after widening. In the
latter case [LLVM's fmuladd](https://llvm.org/docs/LangRef.html#llvm-fmuladd-intrinsic)
also permits separate multiplication and addition. Each finite
binary32 factor is an integer below `2^24` in magnitude times a power
of two from `2^−149` to `2^104`. Its product with another such factor
needs at most 48 significant bits. All nonzero products have magnitudes
between `2^−298` and `2^256`, hence are exactly representable as doubles.
The pass leaves required `llvm.fma` calls alone.

The compiler emits a 32-lane sum and magnitude reduction, folding
corresponding halves before a scalar tail. It uses the split radius
and retains the original narrowing on the common exit. Failure at
the length test jumps directly to the old loop. A failed certificate
repeats the reads and the computation. The tests use initialized,
stable arrays including aliases and the [same machine and environment
conditions](ordered-llvm.md#conditions-where-the-argument-stops) as the
square pass. Both passes check [SSE2](ordered-llvm.md#excess-precision-with-sse2-disabled).
An explicit freeze before branching prevents poison from directly
controlling the speculative path. Full refinement on arbitrary IR,
code motion by subsequent passes and memory behavior remain unproved.

The trip count may be any loop-invariant i64. This is needed for the sum
of rows in llama.cpp
[ops.cpp](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/ops.cpp),
where the frontend masks a loaded dimension with `2147483647`. After control has entered the preheader, take one
[frozen value](https://llvm.org/docs/UndefinedBehavior.html#the-freeze-instruction)
and use it for *all* exit comparisons, including the old loop.
For a defined width this is the original count. For an indeterminate
one this commits to the same choice on every comparison. A poison
exit condition already makes the original branch undefined. If the
length test succeeds the old loop, with this choice, addresses exactly
the same indices `0,…,n−1`. There are no stores or synchronization in
that loop. A zero count cannot enter speculation even for a hand-written
do-while loop. The C regression places data immediately before a guard
page and checks that negative truncated widths can skip a null base.

[Tests](../tests/kernels/signed_llvm.py) exercise Clang with contraction
on and off, an instrumented `opt` version, and a mutant with the guard
forced true. On the 9950X, x86-64, x86-64-v3 and znver5 builds matched
the integer reference for both contraction policies on the input
multiply-add. The endpoint operations remain split. The tests also
isolate the length branch at and beyond the largest legal sizes without
allocating or summing those rows. Negative controls include altered
strides, an extra store with unchanged instruction count, extra uses,
fast flags, operand bundles and conflicting target features. An
independent check of the C objects looks for packed binary64 addition
in each versioned function. These checks establish behavior on a
finite panel. They do not prove the matcher or the LLVM backend.

## Relationship to earlier work

[Rump, *Computable backward error bounds for basic algorithms in linear
algebra*](https://www.tuhh.de/ti3/paper/rump/Ru14c.pdf) gives an
error bound using the leading binary place of a computed magnitude
sum with the same tree. Lemma 1 includes the six-element example
where changing trees breaks that bound. Lemma 2 gives the equality
family above. The independent-tree argument here counts the successive
spacings, including exponent transitions. The two concrete families
are prior results reproduced in Lean.

[Kapre and DeHon, ARITH 2007](https://nachiket.github.io/publications/fp-accum_arith-2007.pdf)
already use optimistic parallel evaluation and iterative repair for
ordered accumulation. Here the observable narrowing allows a single
decision for the entire row. Ambiguous rows run the original fold.

[CertiSum](https://arxiv.org/abs/2611.21584) also computes a sum and an
absolute-value bound with native arithmetic, checks the result at run time
and repairs failures. It certifies that the sum is exact. The guard here
certifies equality with the narrowed serial sum.

[Neal's superaccumulators](https://www.cs.toronto.edu/~radford/ftp/xsum.pdf)
target the correctly rounded exact sum, and
[reproducible summation](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2015/EECS-2015-229.html)
targets one result for every order. Either can differ from the serial
result. The independent-tree bound and the mixed-precision certificate were
not found in earlier work. Their priority is unresolved.
