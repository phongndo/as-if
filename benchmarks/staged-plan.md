# Removing both operations in a staged reciprocal square root

## First x86 test

Target Ryzen 9 9950X on z, one pinned physical core. Compare AVX-512
implementations of binary32 `1.0f/sqrtf(x)`. Both operations round to
nearest, ties to even. Gradual underflow, no observation of errno, traps,
or flags. No replacement by a single rounded reciprocal square root.
Check [every binary32 input](../tests/cross/staged_root.c) against
independently compiled hardware operations before timing. Compare all
output bytes before and during each measurement.

The primary question is whether the checked estimate and residual
kernel can improve throughput over native vector square root followed
by vector division on 4,096 hot positive inputs. Secondary tests cover
the unchecked positive-domain arithmetic alone, a source-level loop
compiled at full optimization, streaming, fallback frequency, a chain
of dependencies and a graphics operation that also produces and uses
the length. Keep negative results. Evaluate both link orders separately.

* Clang 23 on z. Use C11, `-O3 -march=znver5 -mprefer-vector-width=512
  -fno-fast-math -ffp-contract=off -fno-math-errno -fno-lto`. Compare
  unaligned contiguous vectors, with naturally aligned test buffers.
  Both explicit vector arms can interleave independent vectors. Include
  address arithmetic, loads, stores, tails where present and dispatch
  inside each call. Inspect assembly. A separate compiler study would
  be needed to assess pass cost or profitability on arbitrary programs.
* Hot positive inputs are random significands with biased exponents
  125 through 128. Also test 16 and 259 elements, the full fast range
  sampled uniformly by exponent, and a stream of 16,777,216 elements.
  In a random mixed workload set one input in 128 in expectation to
  zero. Force every vector to fall back in a control by replacing its
  first element with zero. Keep the same positive inputs elsewhere.
* Use 4,096 dependent updates in units of scalar elements (256 successive
  full vectors), adding a fresh positive vector to the previous result
  before each step. Return the final vector. For 4,096 3D vectors in
  separate component arrays, compute `s = (a*a+b*b)+c*c` followed by
  `r = 1.0f/sqrtf(s)` and output `(a*r,b*r,c*r)`. Draw components of
  both signs with the same magnitudes as the hot test. The unchecked
  implementation requires a proof of the input range. These are
  synthetic workloads.
* Follow [the trial protocol](README.md). Use seeds 11, 29, 47,
  calibrate on the faster arm, warm up both, then 30 randomized
  paired blocks per layout and seed. Report ns per scalar element
  (per 3D vector for normalization), paired median speed ratios and
  per-configuration percentile intervals using 10,000 block resamples.
  Reject entire sessions under the host activity or wait limits.
  Postpone timing while local sweeps or builds run. No outlier removal
  and no selecting the faster layout or seed.
