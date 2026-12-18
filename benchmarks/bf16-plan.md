# Packed BF16 trials on z: plan before timing

The observable is the [BF16 row](../docs/bf16.md) in contiguous 16-bit
storage, for every FP32 word. Input and output are disjoint. Exceptions are
masked; the conversion itself should leave MXCSR unchanged. The benchmark
is single-threaded and in-process. The main question is how much exact
subnormal handling costs, including the tail. No model-level prediction.

## Discovery

Use exploratory paired trials to select an assembly loop. Include Clang's
integer row, the hand-vectorized integer round/NaN/pack algorithm, the
one- and two-source hardware lift algorithms, an adaptive test, and the
bare hardware conversion. The last has different semantics: only compare
it on data where the outputs agree. Test unroll factors, masking, and
branching if useful. Exploratory timings are for selecting candidates,
never part of the confirmatory estimates.

## Confirmation

* Freeze one candidate in a separate change before measurement. Require
  `make check replay packed-all` including a full 2³²-word sweep of
  candidate and integer/relaxed controls, mixed lanes, guard pages and
  MXCSR modes. Check every benchmark output before timing. Abort on any
  mismatch and retain a failing case. Hash input and output with SHA-256.
* Primary: **4096 elements**, aligned, dense finite values, comparing
  the candidate against both `as_if_row` and `packed_integer`. Report
  both paired median ratios and the slower speedup as the conservative
  comparison. Include an independently compiled library comparator where
  the same bytes are required. Report bare hardware separately.
* Controls: length 33, length 4099 offset one element in each buffer
  with a subnormal crossing the vector/tail boundary, zero-rich and
  uniform-bit-pattern rows, and 16,777,216 aligned elements (96 MiB
  combined). Include short tails and behavior of nonselected algorithms.
  Use deterministic integer input generation with recorded seeds. Also
  compare the same code relinked with a different function layout.
* Linux, pinned single physical core with idle SMT sibling on the Ryzen
  9 9950X; host quiet, no competing builds/replays, no governor changes.
  Use the repository Clang 23.1.5 flags (`-O3 -fno-fast-math -ffp-contract=off
  -fno-lto`), `-march=native` for the timing builds, same settings for
  all timed C variants. Time calls on warmed buffers with
  `CLOCK_MONOTONIC_RAW`, batching short rows to at least 0.5 ms per arm
  in calibration. Keep the batch size fixed within each pair.
* Three seeds (11, 29, 47), 30 independent randomized-order pairs per
  configuration and seed. No outlier removal. Exclude only entire runs
  for incorrect output, wrong CPU, competing heavy work or measurement
  failure; keep reasons. Normalize to ns/element and **logical** GB/s
  (`6 / ns_per_element`); these are not DRAM counters. Keep block data,
  exact revision, commands, flags, text sizes and CPU context. Summarize
  using `pairs.py`, separately per seed, with 10,000 block resamples.
  Error intervals are conditional on independent blocks on this host.
