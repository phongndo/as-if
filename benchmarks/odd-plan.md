# Vector FMA with a single final half or BF16 rounding

**Primary:** compare the times for stock LLVM and `as-if-odd` to perform
4,096 binary16 FMAs on warm arrays (`hot`), on the 9950X. Stock LLVM
uses double precision and scalar conversion calls on this host. Predict
a large gain against that lowering, and a much closer contest with the
hand-written vectors. BF16 stock is already inexact and its speed is
included only as context. All comparisons require identical output bytes
on the timed inputs.

## Code and correctness gates

Use `make check replay odd-isa odd-shapes bfloat-pack bench-odd`.
See [the LLVM checks and compilation flags](../docs/odd.md#llvm-and-x86-checks).
Give stock and `opt` the same optimized input IR, running the pass last
for `opt`. Use both orders of the three object files and timing harness.
Include scalar or masked tails. Require gradual underflow, nearest even
and masked exceptions; exclude flags, traps and errno. Compare to the
[576-bit integer oracle](../tests/llvm/odd_oracle.h) before measuring,
including every timed input. Run the guard test and the 8,289,540-triple
test per format on the [separate AVX-512 controls](../experiments/odd/controls.c):

* `pair`: the same two directed single-precision FMAs, odd endpoint
  selection, then nearest narrowing (corrected for BF16 subnormals).
* `screen`: first try one nearest binary32 FMA. Recompute a whole block
  using `pair` for a possible midpoint in any lane. Include all results
  below the smallest normal half in magnitude in this fallback.
* `integer`: BF16 only. Two directed FMAs followed by integer rounding.
* `single`: one nearest binary32 FMA, then gradual narrowing. This cheaper
  approximation fails on 19,583 half and 53,930 BF16 test cases.

The controls are differentially checked. The proof applies to the
reflected lane expressions described in the LLVM checks. It does not
establish compilation correctness or certify the additional controls.

## Workloads

Use `python3 -B benchmarks/odd.py --cpu 11 --suite SUITE --out DIR`
separately for each suite. Use both formats and both link orders.
The [input generator](odd.c) uses three xorshift32 draws per element.
In the ordinary case, choose signs and significands independently with
`|a|, |c|` in `[0.5,2)` and `|b|` in `[1,2)`, sampling uniformly in
the encodings. All operands are multiples of 2⁻¹¹ and `b` of 2⁻¹⁰;
the sum has magnitude below six. The exact answer fits binary32,
and any nonzero result is above its minimum normal.

* `hot`: the ordinary case on 4,096 elements (32 KiB of arrays).
* `mixed`: replace approximately 1 in 128 triples with a fixed
  normal-input double-rounding witness for the respective format.
* `tiny`: choose both `a` and `c` from the exponent-zero binade,
  retaining random signs. `mixed` and `tiny` also use 4,096 elements.
  In both omit `single` and stock BF16 due to mismatched semantics.
* `size`: ordinary inputs, lengths 3, 17, 257, 65,539, offset two bytes
  from a cache-line boundary. All other suites are aligned.
* `stream`: ordinary inputs, 16,777,216 elements (128 MiB of arrays).

Use the [paired protocol and host exclusions](README.md), one thread on
CPU 11, seeds 11, 29, 47, preflight, ≥0.5 ms calibration, warmup and 30
random-order pairs per comparison. Time repeated calls to each complete
row and hash the output after each batch. Reject the session on changed
inputs or outputs, timer, affinity or load failures. Report every control
over `opt`, median paired ratio, 95% percentile interval (10,000 block
resamples), ns/element, object sizes, and separately the instrumented
compiler cost. Retain raw blocks and manifests. Report slowdowns too.
