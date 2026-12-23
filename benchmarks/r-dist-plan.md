# Distances in R: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided it
and are not evidence.

**Question.** R's `dist()` sums one pair of rows at a time. The [patch](r_dist/dist.patch) lets
blocks of 32 rows meet, so 1,024 sums are under way at once, and returns the same bits. How much time does that save in `dist()` and in `hclust(dist(x))`?

## Builds

R 4.6.2 from its release archive, with R's own defaults (`-g -O2`, GCC 16.2, plain x86-64, one
thread). Only `distance.o` differs between the arms, and both arms are loaded into one R process.

| Target | Flags of `distance.o`, in both arms |
|---|---|
| `v1` | R's own. This is the **primary** target, because distributions ship it |
| `v3` | R's own and `-march=x86-64-v3` |

**The baseline is R's loop.** On `v3` it is a **weak** one: GCC fuses the product into the chain, which
makes R's loop slower than on `v1`. The report gives absolute times, so that `v3` can be compared
with R as distributed.

**Not a baseline here:** the package collapse has the same idea in `fdist()` for euclidean distances
without missing values. It is another function with other options, and the exploratory log measured it against
stock R only. parallelDist and Rfast change results. `tcrossprod()` with a fast BLAS changes results too.

## Workload

One thread, 26 cases, new data for each seed.

- **`dist`, `tree`**: `dist(x)` and `hclust(dist(x))` for 2,500 rows and 50 columns of normal data.
  More rows would make a part of the session too long.
- Shapes from 3 x 4 to 100 x 20,000. In `d256x1024` the columns are a power of two
  apart, the worst case for R's loop, so it is not a typical gain.
- `maximum`, `manhattan` and `binary`, the last with half ones, which is slow for R's branches, and with 5% ones; three cases with 1% missing values, and `na-few` with
  4 of 100,000. There most blocks need no count.
- `iris`, `quakes`: `hclust(dist(x))` on R's own data sets. `heatmap`, `cmdscale`: other callers of `dist()`.
- `canberra`, `minkowski`, `na-binary` and `d3x4` are **declined**: the patch leaves them to R's own loop, so it can
  only lose there. The driver checks that this loop has the same instructions and constants in both arms, and records it.
  What differs is one test for each call, and for `na-binary` one pass over the data.

## Protocol

As in the [plan for `fmod`](frem-plan.md): paired blocks, 30 per comparison, two link orders,
three seeds, a fresh copy of every library for each seed, byte equality of every output,
sessions on CPU 11 and then CPU 14 at one revision. R's garbage collector runs before each
timed call, outside the time. Every arm is a byte-compiled copy of `stats::dist`, as in R itself. Without that, R compiles
only the first arm, which then gains 1 µs for each call. Each session runs in 32 [parts](parts.py): two targets, two link orders and
eight groups of cases. A part holds whole comparisons with all three seeds, and takes 20 to 40 seconds. All
limits hold for each part by itself. A part is repeated only if the driver rejects it for its host, which it decides
without looking at a time. The archive counts the repeated parts.

## Decisions

- **Primary**: on `v1`, `dist` counts if the 95% interval of all 12 cells lies above 2.5, and `tree` if it lies above 1.3.
- **Two of six.** A comparison blocks graduation if at least two of the six cells (two link orders, three seeds) of
  one session have a median below 0.95. One such cell alone is listed as an accident of placement. This holds for
  every comparison, the declined ones included.
- A declined case with two medians above 1.05 in one session blocks too, because then the harness is wrong. In a
  pilot such a case showed that R had compiled only the first arm.
- **Expected losses**: none over 5%. For fewer than about 20 rows the call itself costs more than the
  sums, so the gain there is close to 1.
- What blocks stays blocked until it is explained, with a new plan and new sessions.
- **Repeated sessions, added 2026-12-23.** Two sessions at `9837c8a2` ran to their end on 2026-12-23 and cannot be archived: the driver
  took the seeds 1, 2 and 3, and [record.py](record.py) accepts only 11, 29 and 47, so that nobody can choose seeds. Our unit
  tests had replaced the function that checks this. They now call it. We had seen the ratios before we repeated the sessions. No
  comparison was below 0.97, and no rule, case or limit has changed. If the new sessions block, they count, not the old ones.
- Comparisons in which either arm differs by more than 1.25 times between its twelve cells
  are listed, whichever arm it favors.

The driver refuses a build whose patch, script, objects or libraries differ from the stamp that
[build.sh](r_dist/build.sh) writes last. [Unit tests](test_r_dist_evidence.py) plant losses, stale builds and damaged sessions.
