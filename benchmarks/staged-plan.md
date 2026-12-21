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

## Second x86 test

The [first trial](evidence/staged-root.tar.gz) disproved the expected
gain on the primary workload. Before any new timing, change the
hypothesis. On this CPU, can the hardware square root overlap with an
estimate and four FMAs for the reciprocal? Test the checked
`VFIXUPIMMPS` version against native on the same hot 4,096-element
workload as the new primary comparison.

* Also test the shortened shared estimate using a fixed residual bias
  against native on the hot workload. Compare the hardware square root
  plus upward update with and without the result fixup. Add an arm
  alternating two independent blocks of 16 between hardware and
  explicit fixup to check if they can share resources. Use this
  alternating strategy only for the hot and normalization tests.
* Repeat the checked fixup comparison on short, tail, mixed, fallback,
  wide, dependent, normalization and stream cases. Include Clang source
  controls on hot and normalization. For normalization also test the
  positive arm.
* Separately measure `1.0f/x` on the original hot input and on signed
  inputs with the same magnitude distribution. Compare a guarded
  version with native division and with a 50/50 split between those
  two. Include positive-only estimates on the hot input. Preserve
  negative signs, subnormal outputs, exceptional values and both zeros
  on the general path. No change to the status flag exclusion.
* Use the same compilation options, timing and rejection procedure,
  layouts, seed set and input generator. The additional libraries
  reverse the object order together with the first arms. Run both the
  new all-word sweep and the integer grid check before measuring.
  Label this follow-up separately since it responds to the first
  trial's outcome.

## Third x86 test with automatic LLVM lowering

The second trial used explicit intrinsics. Can the fixup gain survive
in unannotated C? The primary comparison is ordinary Clang 23.1.5
versus the [late pass](../llvm/UpInverse.h) on 4,096 hot inputs.
Use the [same optimized IR](../experiments/root/inverse.mk) and
`llc -O3` with and without the pass. Check the control text against
direct Clang output. Also compare against ordinary GCC 16.2.0 on the
same source for every case. Inspect the vector width and tails of
all three arms. Include the first trial's unrolled native AVX-512
control on hot, wide and streaming inputs. No vectorization hints on
the new source, no forced preferred width for Clang or GCC.

* Otherwise use the first protocol, with the same CPU, flags, order
  randomization, 30 blocks, three seeds, monitor thresholds, checks
  and two opposite link orders. Verify the compiled loops on every
  binary32 word for the map before timing. Require rejection of a
  mutation using nearest for the first update.
* Map workloads use 16, 259, 4,096 hot (aligned and at a one-float
  offset), 4,096 wide, 4,096 with random zero lanes, 4,096 with
  every sixteenth input zero and 16,777,216 streaming inputs. Add
  4,096 random positive subnormals. Use one scalar dependent chain
  of 4,096 as a control for layout effects on unchanged loops.
* Compare normalization of 4,096 separate-component 3D vectors
  with the same input generator as before. Add a softened pair
  force contribution on 4,096 such displacements with positive
  masses, `d = ((x²+y²)+z²)+2^-16`, `r = 1/sqrt(d)`, followed by
  `((mass*r)*r)*r` and three component multiplies. No reduction,
  position update or complete simulation. In each case the unit is
  one 3D vector. All comparisons require identical output bytes.
* Compilation and setup are excluded. Test this as an explicitly
  selected late pass on known workloads. A default cost model will
  require further work, especially if unmodified control loops show
  substantial layout effects.
