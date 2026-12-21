# Binary32 exponential throughput on Zen 5

The scalar glibc result and direct correct rounding define different
experiments. In both, take every input and output bit seriously. Use
nearest-even, masked traps and gradual underflow. Quiet NaNs preserving
sign and payload. Ignore `errno` and sticky flags. Time separate input
and output arrays, one CPU thread, all widths multiples of 16. Report
ns per element. This does not measure scalar latency, a softmax or a
model speedup.

## Questions fixed before timing

1. Does `rn8x8` beat `wide8` on `compact`? The former has eight lanes, one
   eight-entry permutation and a degree-six polynomial. The latter uses
   glibc's AVX-512 binary64 `exp` with direct conversions at both ends.
   Also compare `rn8x8` with CORE-MATH. The wide baseline is eligible only
   after verifying this particular composition on all binary32 words.
2. Does `fma8` beat the actual scalar `expf` on `compact` while preserving
   this host's output words? Keep the two known dispatch differences.

The primary build is Clang. Replicate independently with GCC. Performance
was unknown at registration. Correctness sweeps and instruction inspection
preceded this plan. No selection of a winning table size from these times
counts as a confirmatory comparison.

## Builds and alternatives

Use Clang 23.1.5 and GCC 16.2.0, `-O3 -march=znver5 -fPIC -fno-fast-math
-ffp-contract=off -fno-math-errno -fno-lto`, separate translation units,
real calls to the named scalar and vector library functions and two
opposite object orders. Pin both linked images and all measured code
objects. Check linked loops, function addresses and dynamic callees.
Use the [array methods](../tests/kernels/expf/methods.c) and
[controls](exp_controls.c) unchanged. Compile the unmodified
[CORE-MATH](https://core-math.gitlabpages.inria.fr/) `expf.c` at revision
`df4d068f2408344133a0963b08b80ef6b0752fd2` separately with contraction
enabled (`-ffp-contract=fast`), keeping its environment pragma. The
compilers differ in whether they actually fuse. Use the installed glibc
2.44-57 scalar and vector libraries from the exponential ledger.

Check the native objects against the MPFR reference and glibc in ordered
and mixed vectors before measurement. For each fixture regenerate expected
words from the reviewed MPFR tiles, constant regions or the actual library
called directly as appropriate. Independently check the first and last
word, every interior output byte and the input buffer. Run the timer with
a counting callback at one, two and seven repetitions. Check the timing
loop in disassembly. Include complete array calls, tail handling as
specified below, loads, stores and fallback paths.

## Fixtures

- `compact` has 4,096 contiguous elements, aligned to 64 bytes. Draw
  independent pseudorandom integers 1 through 2²⁴ inclusive, multiply
  by −2⁻²⁰ exactly. `short` has 16 such elements. `offset` has 4,112
  elements starting one float past alignment in both buffers.
- `d0` and `d1` contain the 200,058 unmodified logits of each of two
  Inkling 2 Mini decode steps on the M5 Pro CPU, shifted by their own
  maximum with binary32 subtraction. Append six −∞s for exactly 200,064
  inputs. Count all six zero outputs. This is explicit padding for every
  arm and does not measure an unpadded tail.
- `stress` mixes signed zeros, extremes, subnormal inputs and outputs,
  exceptional words and the exponential design witnesses, repeated to
  4,096 elements in seeded random order.
- `stream` has 10,485,760 elements. Repeat a 65,536-element random tile
  drawn as for `compact`. The data occupy 40 MiB in each direction. Report
  logical bytes, without assuming DRAM access or cold caches.

Use seeds 11, 29 and 47. Keep the two captures identical across seeds.
At each seed and layout, on each case, pair `host` with `fma8` and
`wide8` with `rn8x8`. Except on `stream` also pair `core` and `old16`
separately with `rn8x8`, `host` with `fma4`, and `wide4` with `rn4x2`.
For `compact` and `d0` include scalar `via64` versus `rn8x8` and compare
each other table size with `rn8x8` at width eight. At width four compare
`rn4x1` and `rn4x8` with `rn4x2`. Use the four-lane path of the
native build, which may include AVX-512VL instructions. On the same two
cases separately pair the two glibc binary32 vector functions `mvec8` and
`mvec16`. They must agree on those arrays. Their results satisfy neither
of the primary contracts globally. Report only their own throughput.

## Analysis

Apply the [paired protocol](README.md) and activity exclusions including
schedstat, on the quiet Ryzen 9 9950X CPU 14, sibling 30. Use `trial.Session`.
Randomize order within each block, calibrate both to at least 0.5 ms for
the faster arm, warm up, then measure 30 independent blocks per combination.
Retain the medians, paired median time ratio and 95% percentile interval
from 10,000 paired bootstrap resamples for each combination. Do not pool
seed, compiler or link order. Reject and record whole failed sessions.
Report losses and ambiguous results. No outlier trimming or optional
stopping. Never compare unequal outputs as a speedup.
