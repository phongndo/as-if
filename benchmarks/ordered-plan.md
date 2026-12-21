# Clang ordered reduction trial

The primary question is how much faster the same C row-normalization
loop runs after loading the experimental plugin at Clang -O3. The
primary comparison is stock versus optimized on d0. The primary
correctness criterion is every output word of every row. Preserve the
[previous contract and timing protocol](mean-plan.md) including
epsilon, gradual underflow, disjoint buffers, one core, calibration,
synchronization, paired random order, 30 blocks, seeds 11/29/47,
10,000 resamples per configuration, both link orders and activity
limits. Treat any mismatch or missing path as failure. Retain all
regressions. No whole-model latency claim.

An exploratory pass measured d0 and synthetic cases with the same
loop. The first prototype left odd widths unmodified. A subsequent
pilot tested the scalar tail. Separate exploratory runtime kernels
tried shared reciprocals, an endpoint comparison after normalization,
and row transposes. This confirmation adds GCC, fixed controls,
another captured step and two relinked binaries. The same data helped
develop the algorithm. There is no independent model holdout.

## Arms

Compile [the same file](../tests/llvm/ordered_mean.c) unchanged in four
ways. Use Clang 23.1.5, Clang with only loop preparation, GCC 16.2.0,
and Clang with the [ordered reduction pass](../llvm/OrderedMean.cpp).
All use -O3 -march=znver5 -ffp-contract=off -fno-fast-math
-fno-math-errno -fno-lto -fPIC -ffunction-sections. Rename symbols
after compilation. Require identical function bytes for stock Clang
and preparation alone, then time only stock of those two. Check for
both a packed reduction and the scalar fallback in the linked plugin
arm. The [same adapter](ordered_wrap.c) tail jumps to each loop.

Compare with the actual installed ggml operator and the previous
guarded and tile8 kernels. Check tile16 and serial as additional
correctness controls. Only the compiler arms need an extra tail jump.
Also compare the separate runtime implementation that uses a shared
rounded reciprocal and tests equality of both final scales. This
optimization requires that the narrowed mean has no other observer.
Keep the expense of all missed speculations and rereads in the timer.

## Inputs and analysis

Reuse both 400-call Inkling 2 Mini captures and all synthetic cases
in the previous plan. Add a mixture replacing 16 of the 128 wide rows
at fixed pseudorandom positions with ambiguous rows. Also scale the
16 ambiguous rows by 1/4 to produce distinct narrowed endpoints but
equal scales. These stress tests compare mechanisms and give no
estimate of natural failure frequency. Preflight all arms on all
fixtures. Require the hand-written mean and scale guard counts
predicted in [the driver](ordered.py). The compiler's executed branch
is checked separately on instrumented IR. The timed code has no
counters. Inspect both linked timers and verify their call sequences.

The exact matrix and trial order are fixed in `schedule`. Within
each seed and layout report the median of paired time ratios and
the percentile interval. Report ranges over sessions without pooling.
Use time per element and per complete captured step. Denote a ratio
below 1 as a regression. If an activity gate fails, retain the failure
log and rerun the entire layout with identical settings. The fixtures
are resident and reused. A repeated one-row call measures throughput
on a hot working set. The larger stream cycles through five descriptors
with disjoint storage, totaling 40 MiB per array.
