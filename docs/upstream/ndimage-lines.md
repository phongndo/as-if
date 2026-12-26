# Draft SciPy proposal for the uniform filter

Unsent. [SciPy's contribution policy](https://scipy.github.io/devdocs/dev/conduct/ai_policy.html)
requires human review and submission. Include an accurate account of AI
assistance. Start with the uniform helper from the
[experimental patch](../../benchmarks/scipy_ndimage/lines.patch). The patch
currently changes several filters, so a smaller diff needs its own measurements.

[Later measurements](../ndimage-linked.md) apply to a narrower caller.
Before submission, retain the original buffering for views whose storage
independence is unknown. [Two mappings of one file](../line-visibility.md)
demonstrate why comparing virtual address ranges alone is insufficient.
[One page mapped twice](../ndimage-linked.md#one-page-in-two-rows)
also defeats a same-base test. Keep the original order of destination
writes wherever words may physically coincide.

## Proposed discussion

Would ndimage accept a change that runs the existing uniform-filter recurrence
on a group of independent lines at a time? The goal is to preserve the order
of the floating-point additions for each line. This is a related use of the
idea in [issue 27102](https://github.com/scipy/scipy/issues/27102).

The [prototype](../ndimage-lines.md) leaves boundary handling in the caller.
For each group it computes the first window in order and then slides it along
the lines. Adjacent lanes advance together. The scalar path handles the tail.
The [compiled helper](../machine-code.md#the-uniform-filter-of-scipy)
returns the number of lines it processed. Its proof permits a different NaN
payload and assumes separate input and output buffers. Shared NumPy views
require separate checks in the wrapper.

Our strongest evidence for a speedup comes from a single Zen 5 machine.
For a size-five filter, the [archived timings](../ndimage-lines.md)
give 2.68–2.86× for 1080 × 1920 float32 images and 1.53–1.58× for
2000 × 2000. The [short cases and Apple results](../ndimage-lines.md#limits)
are reasons to keep the initial scope small. On Apple silicon the wider
patch can change low bits in long filters.

Would you prefer an internal helper restricted to the current running sum?
A compensated sum such as [PR 27355](https://github.com/scipy/scipy/pull/27355)
would need a different reference calculation.

## Before submitting

1. Extract the helper against the current target branch. Check the recurrence
   and scalar tail against that branch, especially when a large value leaves
   a window of much smaller values.
2. Repeat the [tests](../../tests/ndimage_lines.py) on the reduced patch,
   including partially overlapping views, negative strides, boundary modes,
   NaNs, short rows and SciPy's own tests. Check each architecture separately.
3. Repeat the [timing plan](../../benchmarks/ndimage-lines-plan.md) against
   both the wheel and an unmodified build. Pair each timed compiler with
   the actual linked helper bytes before attributing a proof to that build.
