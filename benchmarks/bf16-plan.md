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

## Selection and confirmation matrix

Freeze `as_if_bf16_row` from `86f9532c5729d5f4f29983f7e0f2799711e1d9a1`,
text SHA-256 `dbdde472aec78b02ead9645ca3e6275cdf6537b0c99730cce258f2eb8483fea9`.
The design probes two groups at once, then switches permanently to
correction on a zero. The choice addresses both dense rows and the
repeated recomputation seen with `probe64` on zero-rich rows. It also
keeps the entire tail inside the verified function. Two preliminary
screening runs showed substantial concurrent CPU activity in their
cumulative tick counts. Exclude them from performance evidence.

Build `make bench-bf16`. Use `python3 -B benchmarks/bf16.py --cpu 11
--suite SUITE --out DIR` once for each independently recorded suite below.
Every comparison uses the same [System V call loop](repeat.S). Reverse
the link order for a second layout. Check the mapped candidate digest
in each library. `as_if_row` is Clang's vectorized integer conversion.

* `primary`: both planned baselines, ggml CPU and reference rows, public
  and bare hardware rows (relaxed), and `packed_lift`, `packed_adaptive`,
  `pair128`, `probe64`. Each ratio is baseline over selected candidate.
  The internal controls are alternative algorithms from the search.
* `controls`: both planned baselines, ggml CPU and `packed_lift` for
  lengths 33, 4099, the two additional 4096 distributions, and aligned
  dense lengths 576 and 1536 observed in inference.
* `stream`: both planned baselines for the 96 MiB sweep.

All use the original seeds, sample counts, calibration and checks.
The assembly uses the same bytes for both layouts; the results describe
the fixed binary and processor. Apply [the host checks](README.md#host-activity)
to each whole suite.
