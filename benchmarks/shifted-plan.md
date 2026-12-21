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

## Second CPU trial

The first trial made setup the limiting cost for short arrays. Before
timing any other sorting implementation, keep the first trial's compiler,
schedule, machine, statistics, guards, layouts, fixtures and denominator.
Add N=128, 512, 1024 and a pathological all-equal array of length 256
(the first 64 samples replaced by repeated copies of the first offset,
and every query set to the same value). Still include the unaligned raw
fixture. Use both orders of the same object list. Compile two new methods.

* `network` sorts 128 directed keys with fixed bitonic merges.
* `ordered` sorts the 64 offsets by numeric value with NaNs last,
  then merges two sorted runs of cutoff keys. Infinities and both
  zeros must obey the original strict predicates. Both arms use the
  existing register lookup, including the same tail path.

Check complete heaps against the sorted oracle before timing, including
duplicate runs, nonfinite words and random keys. Test the network's
compare-exchange stages with independent binary cases. The primary ratio
is `offsets` versus `ordered` at N=256 including all preprocessing.
Also pair `offsets` against `network` and `permute`, pair `network`
against `ordered`, and pair `permute` against `ordered`. A method beats
the direct loop only at sizes where the evidence supports that specific
comparison. Do not use exploratory thresholds chosen after seeing the
results as evidence of dispatch performance.

## Third CPU trial

Test the strongest surviving implementation against alternative controls.
Keep `ordered` including all preparation and the direct `offsets` arm.
Use the first trial protocol, now compiling all arms both with Clang and
with the pinned GCC. Append `-fno-trapping-math -fno-math-errno` under
the unobservable flags contract, keep `-ffp-contract=off` and use only
the explicit intrinsics for fused arithmetic. Use the same Clang timer
object across the compilers and check the actual calls in each layout.
Pin compiler versions and panel identities. Use both forward and
reversed link layouts per compiler.

* `packmask` combines eight 16-bit masks into two 64-bit popcounts.
* `lanes` accumulates the two predicates separately with several
  simultaneous query vectors, then sums their totals.
* `twoheap` sorts only the 64 offsets, treating NaNs like positive
  infinity. Query that single 64-word heap twice per lane with actual
  RN32 subtraction before each comparison. This control gets search,
  preparation reuse and register lookup without a change of variable.
* `plain` is the ordinary source loop with auto-vectorization enabled.

Pair each competitor and `offsets` directly against `ordered`. Also
compare `offsets` to `packmask`. Use all second-trial distributions
except the 512 and 1024 bridge sizes. Primary contrasts are `twoheap`
versus `ordered` at N=256 and 262,144 for each compiler. Report separate
estimates per seed and layout and the frequency of paired losses. Reject
claims of universal superiority if even one competitor or distribution
reverses them. No retiming a valid run on account of its results.

## Fourth CPU trial

Can faster heap preparation move the crossover on short arrays? Keep
all third-trial cases, seeds, compiler flags, target, reversed layouts,
validation, timer object and pairing protocol. Repeat `ordered` and
`twoheap` from that trial with full preparation. Include preparation
in all new arms. Precommit these changes and contrasts before timing.

1. Replace scatter to heap order by splitting consecutive vectors into
   odds and evens using register shuffles. Keep the odds as the last
   level and recurse on evens. Test both `shuffled` for the merged
   128 cutoffs and `direct` for sorted subtraction on 64 offsets.
2. In `pivots` invert the key encoding on the 128 cutoffs once, so
   each query uses ordered floating comparisons without encoding the
   input. Keep the shuffles above. Retain any regression.
3. In `upper` compare the three upper pivots in parallel to reduce
   dependent lookups at the cost of an extra comparison. Keep the
   shuffled integer table and the same lower levels.

Pair `ordered` with `shuffled`, `twoheap` with `direct`, `direct` with
`shuffled`, `shuffled` with `pivots`, `shuffled` with `upper`, `direct`
with `pivots` and `direct` with `upper`. Primary comparisons are
`direct` versus `shuffled` at 64 and 256 queries and `shuffled` versus
`pivots` at 262,144, separately per compiler. Include loss counts,
the original controls, and changes of direction between compilers.
Only interpret speed differences between directly paired arms. Each
process uses multiple dependent samples from one run. Do not use
the within-session intervals to infer uncertainty across machines.
Reject incomplete or misordered measurements. Keep the entire
session even when the original implementation wins.
