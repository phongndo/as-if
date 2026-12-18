# Comparing a rounded quotient without division

`RN(x/y) > c` occurs in threshold tests such as intersection over union.
Both operands vary. The strict comparison is ordered: a NaN returns
false. Assume binary arithmetic, round to nearest with ties to even,
gradual underflow, and no observation of exceptions or of the quotient
itself. The two rules below allow **every input word**, including NaNs,
signed zeros and infinities. The threshold is positive, finite and normal.

In binary32, take `x = 0x3eaaab47`, `y = 0x3f8e3965` and
`c = 0x3e99999a` (`0.3f`). The rounded quotient equals `c`, so the test
is false. `RN(y*c) = 0x3eaaab46` is one step below `x`, so moving the
denominator across the comparison gives a false positive. Even at
`c = 0.5`, `x = 2u, y = 3u` with `u` the smallest positive subnormal
gives a false negative: `RN(y*0.5) = 2u`.

## Rules

Use `a = bitcast(bits(x) XOR (bits(y) AND sign_mask))` and `b = abs(y)`.
This moves the sign of `y` to `x`, including when `y` is negative zero.

* For `c = 2⁻ᵏ`, `k ≥ 0`, compare `RN(a * 2ᵏ) > b`. At `1` no
  multiplication is needed. At `0.5` the scale is an exact doubling
  up to overflow.
* Otherwise, let `m = (c + next(c))/2` **exactly**. Widen both operands,
  then compare `widen(a) > widen(b) * m`. At the largest finite `c`,
  use the next power of two as the virtual neighbor. The midpoint and
  the product with every finite `b` are representable. Binary32 suffices
  for binary16 inputs; binary64 suffices for binary32 and BF16.

For finite nonzero `b` and nonnegative finite `a`, the rounding boundary
is `b*m`. A tie would force the odd factor `2M+1` of the midpoint, where
`M` is the integer significand of `c`, to divide the significand of `a`.
That numerator is nonzero and has at most `p` bits; the odd factor has
`p+1`. At a subnormal threshold this argument fails. For example,
`RN(3u/2) = 2u` is strictly above `u` even though the exact quotient is
the midpoint. The no-tie property is established prior work:
[Jeannerod, Louvet, Muller and Panhaleux, §6.1, Corollary 1](https://doi.org/10.1109/TC.2010.144)
discuss its relation to Markstein's Theorem 8.4 and the precision and
underflow restrictions.

For the first rule, upward scaling preserves the grid if exponents are
unbounded. Every grid point above `b` exceeds `b * (1 + 2⁻ᵖ)` by the
spacing bound. This is precisely the relative midpoint offset at a normal
power of two. Overflow of the scaled numerator still beats every finite
`b`. For the second rule the product needs at most `2p+1` bits, including
the extra midpoint bit, and the wider format must cover both exponent
extremes. Neither rule assumes the operands are normal.

Zero over zero and infinity over infinity fail the strict test. A finite
nonzero value over signed zero passes exactly when the signs agree.
Anything over an infinite denominator fails. NaNs stay unordered; the
sign of a NaN is immaterial. These cases also explain the need for
care when deriving other predicates by negation.

## Proof and replay

* [Division.lean](../AsIf/Float/Division.lean) defines division on words
  using exact integer ratios in subnormal units, then proves `no_tie`,
  `normal_gt` and `source`. The signed-zero and invalid cases precede
  the rational rounding step.
* [Divide.lean](../AsIf/Optimizations/Divide.lean) proves `power_correct`
  for any checked `Power` certificate. `transfer_eq` verifies the actual
  `BitVec` sign operations.
* [DivideWide.lean](../AsIf/Optimizations/DivideWide.lean) checks three
  concrete widening relations. `product_repr` bounds both precision and
  exponents, `wide_mul` verifies the rounded operation, and `wide_correct`
  composes the result. `Boundary` checks a proposed midpoint against
  adjacent source words. `naive_product`, `wrong_direction` and
  `subnormal_tie` check the counterexamples by kernel reduction.

Run `make check replay` in the pinned shell. The comparison proofs admit
independent arbitrary NaN results at each operation. Their observable is
one Boolean. They do not prove compiler matching, code generation, hardware
conformance, or a performance benefit.
