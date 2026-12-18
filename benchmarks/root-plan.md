# Square-root filter trials on z

Use `make check replay`, `make bench-root root-edges root-all` and the
[stock and transformed code](../docs/root.md#compiled-loops-and-boundary-sweeps)
before timing. The code under test reads contiguous floating-point arrays
and writes one byte per comparison. Stock and `opt` start with identical
Clang 23.1.5 IR and both go through `default<O3>` and `llc -O3`. Only
`opt` runs `as-if-fma` first. Use `-O3 -march=native -fno-fast-math
-ffp-contract=off -fno-math-errno -fno-lto -fPIC`. Require MXCSR in
nearest-even mode, gradual underflow, exceptions masked. FP flags and
errno are outside the contract.

**Primary comparison:** 2,048 binary32 inputs, ordered `<`, separate
variable threshold per element (`dynamic`), stock over `opt`. Also
report binary64 and `>` alongside it. The extra integer operations and
code size may offset the benefit of removing a square root. For literals
and invariant thresholds, compare against implementations that do no
root or residual calculation inside the loop. Include any regressions.

Generate inputs outside the timing loop using the xorshift sequence in
[`root.c`](root.c). Use two independent draws per element for significands,
with thresholds in `[1,2)` and radicands split between `[1,2)` and `[2,4)`.
The `near` suite replaces the radicand with the rounded adjacent product
or one of its two neighbors. Keep both arrays allocated throughout,
even when only the first threshold or a literal is used.

Use `python3 -B benchmarks/root.py --cpu 11 --suite SUITE --out DIR`
for each independently recorded suite. At each width, in both link
orders, compare stock against:

* `dynamic`: all eight ordered/inverted comparisons, plus AVX-512
  `{rd-sae}` residuals for ordered `<` and `>`.
* `literal`: two strict comparisons against `nextUp(1.5)`.
* `invariant`: two strict comparisons against the first value in the
  threshold array, using the pass and a separate C control that computes
  an exact integer cutoff once per call. Include the setup in the time.
* `near`: two strict comparisons, both residual variants.
* `size`: lengths 17, 257 and 65,539 for ordered `<`, with a literal, a
  variable threshold per element, and the separate invariant control.
* `stream`: repeat the `size` comparisons with 8,388,608 elements.
  This is a large-array control. Actual bytes read depend on which
  threshold is used, and some of the data may fit in shared cache.

The first four suites use 2,048 elements. Apply the [paired protocol
and host checks](README.md) to each suite: seeds 11, 29 and 47, 30
random-order paired blocks per seed and layout, fixed batch sizes after
warmup and calibration to at least 0.5 ms, SHA-256 of inputs and outputs,
and no trimming. Reject a whole session for identity, output, timer,
affinity or host-load failure. Report ns/element and paired median
speedup with 95% interval from 10,000 bootstrap resamples. Also record
object text sizes and `opt -time-passes` compiler costs separately.
