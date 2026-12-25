# Draft LLVM discussion on narrowing an ordered reduction

Unsent. This is a request for design feedback on an opt-in transformation.
The [prototype](../../llvm/OrderedMean.cpp) and [test loop](../../tests/llvm/ordered_mean.c)
are available for inspection.

## Proposed discussion

Can a vectorizer profitably version a reduction when only a narrow observation
of the final sum escapes? Consider a loop that squares binary32 elements,
widens the rounded squares, accumulates in binary64 and narrows once, optionally
after division by the count. [Three terms](../ordered-mean.md#why-the-guard-is-needed)
suffice for unconditional reassociation to give a different result.

For a read-only loop we can try a striped reduction. For nonnegative inputs
the [distance bound](../../AsIf/Optimizations/OrderDistance.lean) encloses
the serial answer in representable steps around the striped result. Observe
both ends using the original division and narrowing. If they agree, use
that result. Otherwise run the original loop. The
[arithmetic theorem](../../AsIf/Optimizations/OrderedStripes.lean) excludes
NaNs and observation of exception flags and intermediate sums.

The [replay](../ordered-llvm.md#results-and-controls) suggests the main
problem is profitability. On the primary capture the prototype was
4.705–5.088× as fast as a strong alternative that keeps eight rows in
flight without changing addition order. With ambiguous rows throughout,
its speed relative to that alternative fell to 0.173×.

Would explicit opt-in at a known call site be preferable to profile-guided
loop versioning here? Which IR restrictions would be required to preserve
observable behavior on a failed speculation?

## Before submitting

Run `make ordered-llvm-extended` on a compatible x86-64 host. Review poison,
undef, speculation, aliasing, excess precision and the floating-point
environment against [the matcher restrictions](../ordered-llvm.md).
Include a stock loop, ordered tiling, a short row and the all-reject case.
A held-out workload must report how many rows fail the guard. The existing
numbers measure a single operator, and the proof leaves code generation open.
