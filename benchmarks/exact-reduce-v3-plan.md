# Integer-valued reductions: third plan

Written on 2026-12-21, before the runs. The pass, builds, cells, expected losses and
decisions are those of the [second plan](exact-reduce-v2-plan.md). Only the benchmark
driver changed.

**Why a third plan.** The second sessions met the primary criterion and broke the
blocking rule. `dot_i` with `-march=znver5` lost at 24, 25, 31, 32 and 33 iterations,
0.62 to 0.87, in all six cells of one library and in none of the other. D1 stays
blocked by those sessions.

**What was found.** In that library file each call cost about 37 more cycles, at every
length. Exploratory runs on the same machine, not evidence:

- 48 byte-identical copies of the file were all fast, three times each. The original
  was slow every time.
- The slow file requested one more code line from L2 on each call. Branch
  mispredictions did not change.
- After its cached pages were dropped, the same file was fast.
- 512 random code placements gave no such case in nine loops at that target, for the
  stock build or the pass.

So the cost came with the physical pages of one file. Why those pages conflict is
unknown. The earlier drivers loaded each file in every process, which repeated one
accident in all sessions.

**Change to the driver.** Each session copies every library once per seed and loads
the copies. A session then samples six sets of pages for each build, not two.

## Decisions

- All decisions of the second plan hold. There is **no exception for placement**: an
  unlisted median below 0.95 in any one cell, at 24 or more iterations, blocks.
- Every comparison in which either arm differs by more than 1.25 times between its
  twelve cells is listed, whichever arm it favors.
- Suites `kernels` and `knn` each run on CPU 11 and then on CPU 14, at one revision. A
  session is repeated only if the driver rejects it, and each rejection is listed.
- The study reports all three sets of sessions.
