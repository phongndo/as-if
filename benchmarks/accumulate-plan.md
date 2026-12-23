# Running sums over rows in NumPy: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided
it and are not evidence. The first sessions of `programs` blocked on 2026-12-23. What
followed is under [What changed](#what-changed).

**Question.** `numpy.cumsum(a, axis=0)` of a C-ordered array walks one column after the
other, a whole row apart from element to element. [`accumulate.patch`](numpy_accumulate/accumulate.patch)
adds whole rows, `out[i] = out[i-1] + a[i]`, in blocks that stay in the first cache. The
results are equal, bit for bit. How much time does that save per call, and in library
functions that use it?

## Builds

[`build.sh`](numpy_accumulate/build.sh) builds NumPy main at `5515fbb2` with GCC and NumPy's release
flags. Only the core library differs. It writes a list of hashes last. The
driver refuses other libraries, and libraries made from another patch or script. Each part records the
list. The reader requires that the timed libraries are on it, and that it names the committed patch
and script.

| Arm | Meaning |
|---|---|
| `stock` | NumPy as it is |
| `lanes` | With `accumulate.patch` |
| `register` | With the loops of [pull request 33591](https://github.com/numpy/numpy/pull/33591), which is open. It keeps the running value of a column in a register |
| `both` | With both |

**Two baselines** give equal results. `stock` is what users have, and `lanes` is compared with it.
`register` is the strongest one we know, and `both` is compared with it, because the two
changes touch different code and would be merged on top of each other.

## Workloads

- **`calls`**: `add`, `multiply` and `maximum.accumulate` along the first axis, ten shapes from
  2 x 1,000 to 20 x 100,000, one with three axes. 1,000 x 1,000 also in `float32`. The narrowest
  width that changes is 32 columns, with 100 and 1,000 rows, also in `float32`, `int64` and
  `timedelta64`. 1,024 x 1,024 stands for shapes whose columns share few cache sets. It favours
  the patch, so it is not primary.
- **Memory.** A worker frees a result before the next call and keeps its memory, see Protocol. So
  results land in memory that is mapped already. `cumsum-new-1500x2000` writes each result into new
  pages. There both arms also wait for the kernel, and the gain is smaller.
- **Kept cells**, which the patch leaves to the original loop: 3 and 31 columns, 10 x 12, 3 x 3,
  the last axis, Fortran order, one axis. They can only lose. The threshold comes from a screen of
  twelve types and six numbers of rows. At 24 columns `timedelta64` lost 7% in an array of 100
  rows, and at 32 nothing lost more than 3%.
- **`programs`**: unmodified library functions. scikit-image `integral_image` and
  `threshold_sauvola`, SciPy `cumulative_trapezoid`, xarray `cumsum("time")`, `numpy.nancumsum`,
  pandas `cumsum`, `cumprod` and a drawdown with `cummax`. The data are random numbers of
  usual shapes. The grid of 365 x 73 x 144 is one year of days at 2.5 degrees. A first choice, 365 x 64 x
  128, was dropped after a rehearsal, because its columns share a few cache sets and `stock` took
  40 ns for an element.

## Protocol

[Paired blocks](README.md), 30 per comparison, two layouts of the library, three seeds, a
fresh copy of the libraries for each seed, equality of the digest of every result, sessions
on CPU 11 and then CPU 14 at one revision.

A session runs in [parts](parts.py), 6 for each suite. A part holds a
share of the calls in one layout, with all three seeds and both baselines. All limits hold
for each part by itself. A part is repeated only if the driver rejects it for its host, and
the archive lists each rejection.

One process cannot hold two builds of NumPy. Each arm has a worker process on the measuring
CPU, which waits while another one works. The worker takes the time, so the pipe is not in it.
It also reports how long it waited for the CPU meanwhile. The limit is 1%, as for the driver.

**The workers keep their memory.** `MALLOC_MMAP_THRESHOLD_` is 1 GiB and `MALLOC_TRIM_THRESHOLD_` 4 GiB
for every worker, so glibc takes all arrays from the heap and never gives it back to the kernel. The driver
reads the page faults of a worker before and after each block, so they include those of hashing the result. If an arm has more than
64 faults in more than 3 of the 30 blocks of a comparison, the part fails, whatever the times are, and
is not repeated by itself. If we repeat one, we keep the refused part and report it here. `cumsum-new-1500x2000` is exempt, because it faults on purpose. The manifest holds the
limits and the faults of every block, and the reader checks both again. The CSV files cannot hold them, because
older studies pin `record.py` and its columns.

```sh
python3 -B benchmarks/parts.py .local/results/accumulate-calls-11 6 -- \
    python3 -B benchmarks/accumulate.py calls --cpu 11
```

## What changed

The first sessions ran at `6e54154d` with glibc's own limits. After a rebase that commit is `a04df947` on
`main`, with the same files for this study. `calls` had no blocking loss on either CPU and
keeps that revision. **`programs` blocked: `sauvola-720p` against `stock`.** Its gains by seed, over two
layouts and two CPUs:

| Seed | Against `stock` | Against `register` |
|---|---|---|
| 11 | 1.32 to 1.34 | 1.17 to 1.20 |
| 29 | 1.12 to 1.31 | 1.14 to 1.18 |
| 47 | 0.60, 0.89, 0.77, 1.32 | 1.06 to 1.15 |

At seed 47 all four arms were slow, and from call to call their time changed by a factor of up to two. In
nanoseconds per pixel, `stock` and `lanes` took 17.4 and 30.1, 27.3 and 29.1, 26.6 and 34.7, 26.9 and 20.2.
At the other seeds they took 17.0 to 19.2 and 14.3 to 15.2.

**The cause is glibc's heap, not the patch.** We repeated the calls of that part in the same order and
counted. These counts are exploratory, taken on a busy host:

- Each call asks for 16 blocks of 7.4 to 7.8 MB, up to 7 of them at once. The requests are the same, in the same
  order, in all four arms and at both seeds that we traced.
- `integral-1080p` runs before it and frees a mapped block of 16.6 MB. From then on glibc maps only
  larger blocks, and it gives the top of the heap back to the kernel when twice that size is free there. So a call of
  `threshold_sauvola` can shrink the heap and grow it again, and most did, by about 40 MB.
- That costs 1,700 to 9,400 page faults for each call. Whether it happens depends on where the blocks came to lie. In one
  replay a worker with `stock` had none in its median call, and those of the three other arms had about 7,600.
- The cost of a fault varies too. NumPy asks for huge pages for such arrays. The host had none left at that time, and the
  kernel then tries to make some and mostly fails. With about 9,300 faults each, 20 calls of `lanes` took 20 to 43 ms.
- **The seed itself does not matter.** With the seeds in reverse order, seed 47 was like the others. Its worker is the last
  one of a part. We think that the huge pages had run out by then, but the sessions did not record it.
- With the two limits, trial runs of the driver over all 132 comparisons of `programs` had 0 faults in the median block
  of every arm. 14 of the 264 arms had one or two blocks above 64, with up to 448 faults. In half of `calls` one arm had
  three such blocks, which is the most that the rule allows. We have not found out where these few come from.

**We made this change after seeing the blocked sessions, and it removes a cost that users can have.** So it narrows the
claim, see Decisions. The driver judges a part by its faults and never by its times. The patch, the build, the
worker, the calls, the seeds and the rule for losses are unchanged. Only the limits and the count of faults are new. The driver sets them for both suites, so a new run of `calls` would have them too.
The [reader](accumulate_evidence.py) replays the blocked sessions as well.

## Decisions

- **Primary**: `cumsum` of 1,000 x 100, 1,000 x 1,000 and 1,500 x 2,000, and `integral_image` of
  512 x 512 and 1,080 x 1,920 `float64`, `lanes` against `stock` and `both` against `register`. A
  comparison counts if the 95% interval of each of its six cells lies above 1.5, in both sessions.
- **A loss blocks graduation** if at least two of the six cells of one session have a median below
  0.95. The changed patch then needs a new plan and new sessions. One such cell alone is an accident
  of placement and is listed. In rehearsals single cells of tiny calls moved by up to 6%, in both
  directions.
- **The kept cells can only lose, so a second rule holds for them**, and for the frame of 10 columns:
  a median over all twelve cells below 0.97 blocks too. We did not choose the rule that one cell
  blocks. In a rehearsal it would have blocked in 3 of 120 cells, each in a comparison of its own.
- **There are no controls.** Every call runs `PyUFunc_Accumulate`, which the patch changes, also where it
  keeps the original loop. By a count the patch adds 35 instructions to the 6,800 of a 2 x 2 call.
- **Expected**: no loss. Kept cells lie between 0.95 and 1.05, since the patch only adds a test of
  the width there. The patch does nothing for a frame of 10 columns. `timedelta64` of 100 x 32 is
  the weakest cell that changes, 1.02 to 1.04 in the rehearsal.
- **`programs` now answers a narrower question**: the gain when a process keeps its memory. Users have
  glibc's defaults. The study must also give the gains of `threshold_sauvola` with those, from the
  blocked sessions.
- **The gain in a library function is smaller than in the call.** In the screen `threshold_sauvola`
  gained 1.3 against `stock` and 1.2 against `register`, and the pandas, xarray and SciPy calls 1.7 to
  5.5 and 1.2 to 2.4, apart from narrow frames. All are reported. Only the primary cells carry the claim.

## Excluded

- Other processors, compilers and more than one thread.
- Which NaN is kept where two different ones meet. The benchmark data have at most one kind.
- Types other than `float64`, `float32`, `int64` and `timedelta64`, and ufuncs other than `add`,
  `multiply` and `maximum`. The screens covered more, the claim does not.
