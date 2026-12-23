# Exact `mean` and `stdev` for Python: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided
it and are not evidence.

**Question.** [`statistics.patch`](cpython/statistics.patch) adds numbers exactly in C where
Python's `statistics` module adds them as fractions. The results are equal, bit for bit.
How much time does that save per call, and in a small program that reads its numbers?

## Builds

[`build.sh`](cpython/build.sh) builds CPython main at `dd30705c61a7` (3.16.0a3+) with GCC and
its default release flags, without profile-guided optimization.

| Arm | Meaning |
|---|---|
| `stock` | `Lib/statistics.py` and `_statistics` as they are |
| `patch` | Both with the patch |
| `python` | [An exact version](cpython/python_only.py) without new C code. It calls `fsum` until nothing is left |

The arms run in one process of the same unpatched interpreter. `stock` and `patch` have their own
copies of the two modules.

**One build.** `build.sh` ends with `build/cpython/stamp`: the SHA-256 of what it read (itself, the
patch, the header and the list of CPython's sources) and of what it made (the interpreter,
both `statistics.py`, the four libraries of `_statistics` and all other extension modules). The
driver starts only if every one of these files still has its hash and if the stamp names all that
it loads. Each part records the stamp. [The reader](exact_moments_evidence.py) fails if the stamp's
sources are not the committed ones, or if a timed library is not one of the stamp.

**Two baselines** give equal results. `stock` is what Python users have. `python` is the
strongest one we know: nobody ships it, we wrote it for this study, and it takes finite
floats only. In the screen it was 1.7 to 9 times as fast as `stock` for the mean and 1.3 to
2 times for `stdev`. `fmean` rounds the sum before it divides, so its results can differ.
It is not a baseline.

## Workloads

- **`calls`**: `mean`, `variance` and `stdev` of 2, 3, 10, 30, 100, 1,000 and 100,000 floats
  from a normal distribution. `mean` and `stdev` of 10 and 1,000 prices in cents, floats over
  600 powers of two, integers, and a mix of integers and floats. `python` is compared on the normal floats.
- **Declined data**: a list that ends in `True`, a list of `Decimal` and a `deque`, at 3, 10
  and 1,000 items. The helper reads all, one or none of the items in vain, and then the
  original code runs. These cells can only lose.
- **`program`**: [`summary.py`](cpython/summary.py) reads one number per line and prints the
  median, `stdev` and `mean`. Whole processes, from start to exit, with 10, 1,000 and 100,000
  integers or decimals. It is our own script, written like many small tools.

## Protocol

[Paired blocks](README.md), 30 per comparison, two layouts of the extension, three seeds, a
fresh copy of the libraries for each seed, equality of the type and value of every result,
sessions on CPU 11 and then CPU 14 at one revision.

A session runs in [parts](parts.py), 8 for `calls` and 4 for `program`. A part holds whole
comparisons with all three seeds in one layout and takes up to about 40 seconds. All limits hold
for each part by itself. A part is repeated only if the driver rejects it for its host, and the
archive lists each rejection.

One object file has no link order. The second layout puts another object in front of it,
which moves the code.

**Programs** run on the measured CPU, and the script that starts them on CPU 6, in the other half of the
chip. A program reads its numbers from a file under `build/`, which was written just before and is in the
page cache. The kernel counts how long a program was ready to run without a CPU. A part is excluded if that
is over 1% of the time of a comparison.

## What changed

The first form of `program` had the script on the measured CPU too. The library then counts its waiting for
the program as contention. On CPU 11 at revision `64970ed9` all 60 tries of the first part were excluded, 57
for this and 3 for other load on the host. No part was accepted. Only the reasons and the waiting times of
these tries were read, no speed. The rehearsal had not shown it, because it ran with this check switched
off. The `calls` suite runs in one process and did not change, so its sessions keep that revision.

## Decisions

- **Primary**: `mean` and `stdev` of 10 and of 1,000 normal floats, `patch` against `stock`
  and against `python`. A comparison counts if the 95% interval of each of its six cells
  lies above 1.5, in both sessions.
- A cell is lost if its median is below 0.95. All lost cells are listed.
- **Two or more lost cells of the six in one session block graduation.** The patch then changes,
  with a new plan and new sessions. One lost cell alone is listed as an accident. The
  [plan of `LinRec`](lin-rec-plan.md#what-changed-after-the-first-sessions) says why: one loop fell to
  0.45 in one of its six cells, and 120 fresh processes did not show it again. If a whole layout
  is slow, all its three seeds lose, and that blocks.
- **For declined data one lost cell blocks.** There the original code does the same work in both
  arms and the helper's reading comes on top. That cost is what these cells are for.
- **Expected**: declined data and the program with 10 lines between 0.95 and 1.05. No loss.
- The program is reported for every size. In the screen a similar tool gained nothing at
  1,000 lines, because starting Python took most of the time. No claim about whole
  applications follows from the calls.

## Excluded

- Other interpreters, the free-threaded build and builds with profile-guided optimization.
- `fmean`, which the patch does not change.
- `variance` with a given mean, which takes the original path.
