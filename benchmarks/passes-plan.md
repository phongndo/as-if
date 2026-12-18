# Cost of running one LLVM function pass

Run after `make check replay bench-root bench-odd`. Use the pinned
`opt` and `build/AsIf.so` on CPU 11, under the [host-load limits](README.md).
The metric is the **reported pass wall time**, including LLVM's timer
overhead. Exclude parsing, verification, other optimizations and backend
code generation. This is descriptive instrumentation; it does not
estimate end-to-end compile time or claim a speedup.

To resolve `-time-passes`'s 0.1 ms printed precision, copy each known
module's functions with unique names. Retain the constants, attributes,
metadata and intrinsic calls. Verify the input and transformed modules
and reject a missing transformation. Count a whole chain as one site,
and a vector call or comparison once regardless of width.

| Input in `build/` | Pass | Copies | Sites per copy |
|---|---|---:|---:|
| `roots.ll` | `as-if` | 4 | 1,152 |
| `root-input.ll` | `as-if-fma` | 64 | 72 |
| `chains.ll` | `as-if-cuts` | 2 | 1,200 |
| `odd-stock.ll` | `as-if-odd` | 512 | 6 |
| `divide-fixture.ll` | `as-if-divide` | 4 | 1,056 |

`python3 -B benchmarks/passes.py --check` prepares the replicated bitcode.
Then run `python3 -B benchmarks/passes.py --cpu 11 --out DIR` with a clean
parent. It regenerates the bitcode, records hashes, warms up each pass
and the `no-op-function` control once, then runs 30 blocks. Shuffle the
inputs and the order of the two arms in each block with seed 257. Each
observation starts a fresh `opt -load-pass-plugin=build/AsIf.so
-passes=NAME -disable-output -time-passes FILE.bc`. Retain the complete
timer rows and report medians, including the no-op cost separately.
Compute per-copy and per-site time from the pass median without subtracting
the control. Reject the full run for missing timer rows, failed commands,
activity or affinity failure. Repeated functions can benefit from caches;
the inputs are deliberately rich in opportunities for each pass.

## Quotient follow-up

Repeat the same protocol with the newly built plugin, independently
of the original five workloads. Use `make check replay divide-native
difference-native` and `python3 -B benchmarks/passes.py --study quotient
--check` first. Then `python3 -B benchmarks/passes.py --study quotient
--cpu 11 --out DIR`. Each fixture has one site per function. Every
subtraction, division and extension in the two difference fixtures must
disappear. The shared trial harness additionally monitors runnable wait
time for the driver thread. This does not measure wait time inside `opt`.

| Fixture stem (before `-fixture.ll`) | Pass | Copies | Sites per copy |
|---|---|---:|---:|
| `divide` | `as-if-divide` | 4 | 1,056 |
| `residual` | `as-if-divide-fma` | 5 | 768 |
| `mixed` | `as-if-divide-bits` | 5 | 768 |
| `promote` | `as-if-divide` | 9 | 432 |
| `promote_fma` | `as-if-divide-fma` | 11 | 360 |
| `promote_bits` | `as-if-divide-bits` | 11 | 360 |
| `difference` | `as-if-divide-difference` | 40 | 96 |
| `difference_ext` | `as-if-divide-difference` | 20 | 192 |

## BF16 FMA follow-up

Apply the same isolated pass protocol after [the BF16 gates](bfone-plan.md).
Run `python3 -B benchmarks/passes.py --study bfone --cpu 11 --out DIR`.
Both options instantiate `asif::BFOnePass`; distinguish them by the
pipeline and the emitted FMA counts. On shared inputs require identical
source and replicated bitcode hashes between the two passes. Count
each original BF16 FMA site once, including vectors that produce two
binary32 FMAs. The row modules include a second, unaffected half loop.
These measurements exclude subsequent InstCombine and vectorization.

| Input | Passes | Copies | Sites per copy |
|---|---|---:|---:|
| 38 scalar and vector functions | `as-if-bfone`, `as-if-bfpack` | 80 | 38 |
| `bfone-v3-init.ll` | `as-if-bfone` | 1,024 | 1 |
| `bfone-v3-stock.ll` | `as-if-bfone` | 512 | 5 |
| `bfone-v3-force.ll` | `as-if-bfone`, `as-if-bfpack` | 768 | 2 |
| `bfone-zen-stock.ll` | `as-if-bfone`, `as-if-bfpack` | 768 | 3 |

SHA-256 of the eight prepared input records (sorted JSON, including
the transformed module digests) on `z`:
`d9e4d2db299ad30ac76766bd03e45053cdf3f3876afae142b228ac492a9a97bd`.
