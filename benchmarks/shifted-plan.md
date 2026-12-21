# Reusing binary32 comparison boundaries

## First CPU trial

Preregistered on z, AMD Ryzen 9 9950X, Linux x86-64, CPU 14, SMT
sibling 30. Use the pinned Clang with `-std=c11 -O3 -march=znver5
-mprefer-vector-width=512 -fno-fast-math -ffp-contract=off -fno-lto
-fPIC`. Compile each arm and timer separately, link two shared libraries
in opposite object orders. Use the manifest and inspect both linked
timers, arm code, symbol sizes, ISA and indirect calls before reporting.

For each x write the total of [RN32(x−y) > 0xbf317217] and
[RN32(x−y) > 0x3ebc5ab2] over the same 64 y values. Both right
operands denote float words. Ties to even, gradual underflow, masked
traps, flags invisible. NaN comparisons are false. The direct
competitors already eliminate both transcendentals. Each repetition
processes an entire array with the offsets taken from its first 64
values. The same source and separate 32-bit output buffers apply to
every arm. Latency of an isolated comparison is outside the study.

Compare five alternatives to `offsets`, which broadcasts each query
across four ZMM offset vectors and counts ordered comparisons with
mask popcounts. `queries` instead broadcasts offsets over query vectors.
`keys` builds all 128 directed cutoff keys and compares each query
against the unsorted vectors with popcounts. `search` sorts the keys
and uses indexed loads for a parallel binary search. `permute` sorts,
packs search levels and uses register shuffles. `reuse` uses a previously
prepared permute table, measuring only query processing. Include all
preparation in the other arms, including sorting if used. Keep every
result, including where the control ordering or the unsorted scan wins.

Primary comparison is `permute` including preparation against `offsets`
on 262,144 queries. Require a consistent gain against `queries` too
before calling it an improvement over both direct methods. Do not infer a
paired interval between arms measured only against a common comparator.
Include separate `queries` versus `permute` pairs. Report the cost at
64, 256, and 4096 queries. Generate binary32 samples by the Vulkan
benchmark recipe, xorshift32, low 16 bits divided by 65535, scaled to
[−4,4]. Seeds 11, 29 and 47 initialize the generator to `0x9e3779b9`
XOR (seed−11), including the original Vulkan case. Also include
a 259-query, four-byte-offset dataset of raw words with specials and
repeated cutoffs. These are synthetic throughput and setup tests.
Do not generalize to real model speed or workloads with varying offsets.

Before timing compare every output to an untimed direct scalar loop
and the two layouts to each other. Cross-check fixtures with independent
integer midpoint tests. Run `make shifted shifted-full`, include tail,
all-same, nonfinite and threshold controls, and reject incomplete
writes. Use an instrumented call counter outside the timed comparisons
to test the linked timer. Use `trial.Session` per [protocol](README.md),
30 randomized paired blocks per seed and layout, calibrated common
repetitions for at least 0.5 ms per arm, warmup and fresh output poison.
Preload inputs. Exclude hashing, allocation, data generation and correctness
checks. Report median paired time ratios with deterministic 10,000-draw
percentile intervals and time per output. Treat variants as diagnostic.
Reject whole sessions on host activity, scheduler waits, pin loss, dirty
revision, missing coverage, invalid times or incorrect output. Preserve
raw blocks and both input and output SHA-256 identities.
