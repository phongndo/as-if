# Boolean distances in scipy.spatial: plan

**This plan was not carried out.** The run that had to pass before the first session failed twice, see point 6 [at the end](#the-rule-for-the-limits-on-the-size). No official session ran, and none will under this plan. The rest is kept as it stood, because the
[study](../docs/boolean-distances.md) refers to it. The driver, the list of its comparisons and the reader were written, and only their unit tests ran. The build script never ran as a whole. All of them are not in this repository, because no session will use them. The modules that were timed came from single calls of the compiler, the last ones with the options that this plan names.

Written on 2026-12-24, before the runs. Exploratory screens on the same machine guided it and are not evidence.

**Question.** [`bits.patch`](scipy_distance/bits.patch) lets `pdist` and `cdist` of `scipy.spatial.distance` count rows of zeros and ones 64 columns at a time for seven metrics. The result has the same bytes. How much time does that save, and what does it cost a table that has other values?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | The module `scipy.spatial._distance_pybind` of the SciPy 1.18.1 wheel, unchanged |
| `again` | Its source, built here with GCC 14 and the flags of SciPy's release build |
| `pass` | The same with the patch |
| `pass-alt` | The code of `pass`, where every function begins 16 bytes later modulo 64. A script moves them, and the build stops if one stays |
| `blas` | By hand in NumPy: the ones in common from a matrix product in `float32`, one BLAS thread |
| `words` | By hand in NumPy: rows packed into words, and `numpy.bitwise_count` |

The build ends with a stamp: SHA-256 of its sources, of the compiler's version, of the list of unchanged functions and of the four modules. The driver refuses to run if any of these files is missing or differs, and each part records the list. The reader ties every timed copy to it.

Plain x86-64, as the wheels are. NumPy 2.5.5 and scikit-learn 1.10.0 come from their wheels. The wheel of SciPy names GCC 14.2.1. `build.sh` uses GCC 14.4.0. So `stock` and `again` have the same source and are still two different programs.
SciPy 1.18.1 asks for pybind11 below 3.1.0. We take 3.0.4, which was the newest such version when its wheels were made. The unchanged copy `again` has 92.6% of the instructions of the wheel's module, counted function by function. What counts is its time: the reader lists every comparison where `again` is more than 3% faster or slower than `stock`, and the page names them.

Nix's wrapper of GCC adds options for safety and debugging to every call (stack protector, cleared registers, frame pointers and others). `build.sh` turns them off, because the wheels do not have them. It links with SciPy's own list of exported names, so that a module exports one function and calls its own functions directly.
A script looks for the marks of such options and for exported names in the finished modules, and stops the build if one has what the wheel has not.

**Two baselines.** `again` is the same source, compiler and flags without the change, so it says what the change does. `stock` is what users have. A gain has to hold against both, so the faster one decides. Every ratio against either is published.

**By hand.** `blas` and `words` stand for a user who knows that the table is boolean and writes a few lines. They return the same bytes in the comparisons of this plan, which the driver checks. OpenBLAS picks AVX-512 code on this machine, and `numpy.bitwise_count` the instruction for it. The patch is plain x86-64. These comparisons are shown and not judged.

## Workloads

The list has 139 comparisons. A distance is timed as the direct call of the module's function, without the Python code of `pdist` around it, because that would hide a loss in small tables. Ones make up 20% of each table. The first two rows are empty if it has more than five, so that 0/0 occurs.

- All seven metrics on 500 x 100 and 500 x 166 booleans. 166 is the length of the MACCS keys of chemistry. `jaccard` and `hamming` also on 1000 x 166, 600 x 1024 and 200 x 5000.
- The same two metrics with zeros and ones as `float64` and `uint8`, in Fortran order, and with `cdist` for 1, 20 and 200 rows against 2000.
- **Where the patch could lose:** tables next to its two limits, and doubles that are not zero or one, which show it at the first value (`random`) or only at the very last (`late`), from 2 x 3 on.
- **Tables take turns.** SciPy's loops have jumps that depend on the values, and one table that is timed again and again teaches the processor these jumps. It also stays in the cache. So each comparison has 256 tables, or as many as fill twice the last cache of 64 MiB, or for a call of 16 ms or more 16, because such a call goes over its table hundreds of times itself.
  Both arms take the same tables in the same order, half a round apart, so that no arm gets a table that the other one has just brought into the cache. Every result is compared with the one for its own table. Twelve comparisons (their names end in `-repeated`) keep one table, because the old loops are at their best there.
- Whole programs on 1000 x 166 with their defaults: `linkage` of SciPy, `pairwise_distances`, `DBSCAN` and `silhouette_score` of scikit-learn, all with `jaccard`.

## Protocol

[Paired blocks](README.md), 30 per comparison, both placements, three seeds, a fresh copy of every module for each seed, byte equality of every output, sessions on CPU 11 and then CPU 14 at one revision. One thread.

A session runs in 81 [parts](parts.py). Where the pairs of arms of a comparison would take too long, they are spread over two or more parts. A pair always has its three seeds in one part. All limits hold for each part by itself. A part is repeated only if the driver rejects it for its host, and the archive lists each such rejection.

## Decisions

A run is one comparison with one seed, placement and session, so a comparison has 12 runs. `again` has one placement, so `again` against `stock` has 6.

- **Primary**: seven comparisons, each with its own limit. A gain counts if the 95% interval of every one of the 12 runs lies above the limit, against `again` and against `stock`. Each is judged alone. The limits were set on 2026-12-24 at 04:00, before any timing on a quiet host. The first look, inside a build job, is the only number that they rest on. Every exploratory number in this plan is in [`boolean-distances-screens.json.gz`](evidence/boolean-distances-screens.json.gz), and a unit test compares them.

| Comparison | Limit | First look | Why this limit |
|---|---:|---:|---|
| `pdist-jaccard-500x100-bool` | 15 | 31.6 | Half of the first look. The better of the two ways by hand gained 15.3 there. Below that a user should rather write the lines |
| `pdist-jaccard-600x1024-bool` | 50 | 111 at 2000 x 1024 | Again about half. By hand it was 57 |
| `pdist-hamming-500x100-bool` | 4 | 7.8 | Its old loop is the cheapest of the seven, so this is the least gain on a table of ordinary size. By hand it was 4.6 |
| `pdist-hamming-600x1024-bool` | 12 | 25 at 2000 x 1024 | About half |
| `pdist-jaccard-500x100-f8` | 15 | 31.4 | `linkage` hands doubles to `pdist`. This gain must not depend on the type |
| `cdist-jaccard-1x2000x166-bool` | 2 | none | One row against many. Every row of the second table is packed for a single use, so this is the worst case for the idea |
| `linkage-jaccard-1000x166-groups` | 3 | none | The reason to have this in SciPy and not by hand. Below 3 most of the time would be elsewhere |

- **A loss** is a median ratio below 0.95. A comparison blocks if at least two of the six runs of one session lose. One such run alone is listed as an accident. The [plan of LinRec](lin-rec-plan.md#what-changed-after-the-first-sessions) says why. Every loss is listed in the study.
- **Tables that keep the old loop after a look** (`random` and `late`) are judged by the same rule. There the look is pure loss, and at most 5% of the call is accepted.
- **One exception, for the wheel only.** A loss against `stock` does not block if `again` against `stock` is itself below 0.97 for the same comparison in the same session (median of its three runs). Then SciPy's own unchanged source is slower in this build. A loss against `again` always blocks.
- **Controls**: `euclidean` with `pdist` and `cityblock` with `cdist` were meant to be the controls, because the patch does not name them. That is checked, not assumed. A script compares the machine code of each function in `again` and `pass`, with everything that it can call. **In the present build neither is a control**: `pdist` of `euclidean` has other code, and `cdist` of `cityblock` calls functions that have other code. The driver would have refused such a build. This was found on 2026-12-24 at 17:34, after both tries of point 6.
  A loss in a control is listed and does not block. A comparison that is no control is judged like all others.
- Nothing is excluded after the runs. A different output byte in any run stops the session and refutes the claim.
- One machine and one thread. Nothing is claimed for other CPUs, other compilers or a SciPy built for AVX2.

## After a refusal

The [rule for all studies](README.md#after-a-refusal) holds, written here before the first session. What blocks is one of three things: a loss that blocks, a primary comparison below its limit, or a different byte.

- The refused version stays refused, and its sessions are not repeated for another verdict.
- **A different byte ends the study.** The claim is then refuted, and no second attempt follows under this plan.
- After a loss or a missed limit, one attempt with a changed patch may follow. This plan then first says what blocked, what is known of the cause, and which part of the program changes. The comparisons, seeds, limits and decisions stay. A higher limit on columns or pairs is a change of the program only for the comparisons that it sends back to the old loop.
- If something blocks again, the study ends with that result. The refused sessions stay in the archive and on the page.

## The rule for the limits on the size

Two limits decide which calls try bits: the least number of columns, and for tables that are not `bool` the least number of pairs for each row that has to be read. **This rule was written on 2026-12-24 at 04:00, before the scan that it is applied to.**
It was not written blind: a first look inside a build job, at no quiet host, had shown losses below about 16 columns, and for doubles that are not zero or one up to about 33 rows. The patch had 16 columns and 50 pairs then, chosen from that look.

The scan runs the patch without any limit against the module of the wheel, on CPU 11 and then on CPU 14, on one thread and a quiet host. A cell is a metric, a kind of table and a shape. Its value is the median over rounds of the time of the wheel divided by the time of the patch.

1. **Columns.** Steps: 4, 8, 12, 16, 20, 24, 32, 48, 64, 96, 128. C0 is the smallest step from which on no cell of a `bool` table is below 0.95, on either CPU, for any of the seven metrics. The scan also has numbers of columns between the steps, such as 15, 17, 33 and 65. The limit is the next step after C0.
2. **Pairs for each row.** Steps: 0, 1, 2, 4, 8, 16, 24, 32, 50, 64, 100, 150. P0 is the smallest step from which on no cell of doubles with at least the columns of point 1 is below 0.95, on either CPU. The doubles are all zero or one, or all but the very last value, which is a 2. That is the most expensive look in vain. The limit is the next step after P0.
3. **One pair of limits for all seven metrics.** A metric for which no step holds keeps the old loop, and the rule is applied to the others.
4. **One table or many.** Written at 05:00, also before the scan. SciPy's loops have jumps that depend on the values where the compiler could not vectorize, in `hamming` and at least some of the others. A small table that is timed again and again teaches the processor these jumps. A user calls with new data each time.
   So a cell with fewer than 100,000 pairs of values is timed in both forms, with the same table in every call and with another table in every call. The lower ratio counts.
5. **Noise.** Every cell also times a second copy of the wheel's file. If this control is off by more than 2%, the cell is measured once more and the second values count, whatever the patch did in the first. A cell whose control is still off counts as it is. An unfinished scan is not used.
6. **Then a second quiet run checks the build with these limits**, on tables next to the limits and on doubles that fail at the first and at the last value, from 2 x 3 on. A cell there more than 5% slower than today, with a control within 2%, is a failure and is reported as one.

Other types than `float64` are converted first, by today's code as well as by the patch, so a look in vain costs them a smaller share. They are not in the scan.

**Result** (2026-12-24, 06:02 to 06:04, 4,326 cells on each CPU): C0 is 32 columns and P0 is 64 pairs, so the limits are **48 columns and 100 pairs for each row**, for all seven metrics. `hamming` sets both. [`boolean_distances_screens.py`](boolean_distances_screens.py) applies the rule to the record again. The scan is a screen that chose two constants, and nothing is claimed from its times. The patched module of that scan still had the options that Nix's wrapper adds, and the wheel has not. That was a handicap for the patch.

**Point 6, first try** (13:08 to 13:11): 38 of 1,239 cells failed on CPU 11 and 39 on CPU 14. All were tables with 3 to 8 columns, and all but one held doubles other than zero and one. They took up to 0.05 microseconds more a call, and the ratio fell to 0.89. Such a call never looks at the values. It asked for the type and the shape of its table and made an empty bit matrix before it stopped at the limit of the columns.
So the patch now asks for the columns first. The limits and the rule did not change.

**Point 6, second try** (17:06 to 17:09): it failed again. 26 cells failed on CPU 11 and 22 on CPU 14. In 13 and 14 more the control was off by more than 2%, so they are unclear, which is no pass. All 75 have 3, 5 or 8 columns, or 47 columns and a single pair of rows. They took 19 to 53 ns more a call. The lowest ratio is 0.921, and 0.907 among the unclear ones.
12 of the 48 that failed hold booleans and 36 hold doubles other than zero and one. In all of them the patch stops at the number of columns, before it looks at a value. There was no third form of the patch.

**What the patch does more in such calls.** The processor's counters, read at 17:26 for 1 x 1 rows with `cdist` and 2 rows with `pdist`: `cdist` ran 17 to 18 more than `again` and 23 to 25 more than the wheel, and `pdist` ran 9 more than `again` and 14 to 16 more than the wheel, of about 6,400 to 14,200 instructions. So the patch does more work there, but only 0.1% to 0.3% more.
The same counters gave about 110 cycles more than the wheel for `cdist`. The host was busy then, so these cycles are not a timing, and so few instructions do not explain them.

**The compiler builds shared code differently.** The six metrics that the patch does not name, all but `minkowski`, were counted at 17:37 in the same way: `cdist` ran 6 to 7 more than `again` and 10 to 16 more than the wheel, and `pdist` ran 4 more than `again` and 7 to 13 more than the wheel. The assembly says why. With the patch in the file, GCC makes other code for functions that the patch leaves alone: the conversion of arguments in pybind11, `get_descriptor`, and `pdist` of the seven metrics that it does not name.

**The place in memory** (18:00 to 18:02, quiet host, CPU 11 and then CPU 14). 945 cells with 3 to 47 columns and at most 100 pairs of rows: the seven metrics with three kinds of tables, and the six others. Each of four modules was loaded from two files: the wheel, `again`, the patch, and the patch with functions at other places. That last module is `26ff2880d24043dbdd8b0e848ec5a50d61c5f80501d96fe8f84515609cec5589`. It is not the planned `pass-alt`: 368 of its 542 functions are at another place modulo 64, and 191 of the 427 that should have moved by 16 bytes did not.

What the run had to show was settled at 17:27, before it. Either the unpatched copies and the two builds of the patch scatter as much among themselves as the patch loses, and then it is the place. Or the loss is there at both places, and then it is something else.
It showed neither clearly. Against `again`, 129 and 202 cells of the patch were below 0.95 on CPU 11 for its two files, and 32 and 39 on CPU 14. At other places they were 24 and 32, then 89 and 16. The wheel had 67 and 35, then 32 and 32. So the place moves much, and the median call of the patch is still 5 to 17 ns slower than `again` in all four runs. The lowest cell of the patch is 0.862, and that of the wheel 0.873.

**The end.** It was also settled, at 17:14, that the study stops if a cell falls below 0.90 against either baseline or if the diagnoses do not explain the 20 to 50 ns. Both happened. A form of the patch in a source file of its own was allowed at 17:37 and taken back at 17:56, before anything of it was compiled. It is [future research](../docs/boolean-distances.md#future-research).
