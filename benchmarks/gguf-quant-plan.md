# llama-quantize with the scale search in lanes: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided it and are not
evidence. The [last section](#numbers-that-guided-this-plan) lists them. The builds changed on 2026-12-24, after
[a first session was stopped](#2026-12-24-the-first-session-does-not-count).

**Question.** `llama-quantize` spends most of its time in a search for the scale of each group of 16 or 32
weights. The [patch](gguf_quant/lanes.patch) runs eight of these searches side by side and writes the
same file, byte for byte. How much faster is the whole tool, against stock from GCC and from Clang?

## Builds

llama.cpp `0da96df54`, MIT license, with its own release flags. [`build.sh`](gguf_quant/build.sh) holds the commands,
the full revision and a SHA-256 of the source tree. The source and the model are fetched and never committed.
[`release.sh`](gguf_quant/release.sh) runs it with the compiler options of a release, which [`release_build.py`](release_build.py) lists. llama.cpp's release job for x86-64 runs on Ubuntu 22.04 and
sets no compiler options (arm64 takes Ubuntu 24.04 with GCC 14), so these are the defaults of Ubuntu's GCC: checks of the stack and of memory calls, marked jump targets and programs
that can be loaded anywhere. Then `release.sh` reads the machine code and the headers of every program. It leaves no record if one keeps frame pointers or clears registers
as the compilers of Nix make it, lacks one of the checks, or was linked in another way. That signed overflow is not defined any more cannot be seen there; it rests on the empty
`NIX_HARDENING_ENABLE` in `release.sh`. [Unit tests](test_release_build.py) plant each of these faults. The same check passes for four libraries of the official
release b13691 and refuses the programs of the first session (`release_check` in [`hardening.json`](evidence/hardening.json)). Two differences
from a release remain: the compilers are GCC 16.2 and Clang 23.1.5, not GCC 11.4, and llama.cpp is linked into the program.
`ggml-quants.c` belongs to `ggml-base`, which llama.cpp builds without a flag for the CPU, also in a native build. So stock
runs SSE2 code without fused products there, and GCC and Clang give the same file.

| Arm | Meaning |
|---|---|
| `stock-gcc` | llama.cpp as it is, GCC 16.2. **The baseline**, because it is the faster stock build in the screens |
| `stock-clang` | The same with Clang 23.1.5 |
| `lanes-gcc` | **The patch**: plain C, one file, no flag, no intrinsics |
| `clones-gcc` | The patch and one attribute, `target_clones("default", "avx2")`. It shows what is left if ggml-base could use AVX2 |

`lanes-clang` and `clones-clang` are built and checked for equal bytes, and not timed. All arms are whole programs and must write the
same bytes. No arm trades quality for speed.

**Where the clones work.** `target_clones` chooses the copy at load time through ifunc, which needs ELF and a C library that supports it. The
[patch](gguf_quant/clones.patch) asks for x86-64, `__GLIBC__` and no `-mavx2`. Everywhere else the macro is empty, and the build gets the
plain functions of `lanes`:

| Target | What it gets |
|---|---|
| Linux with glibc, GCC or Clang | Both copies |
| musl | Plain functions. The test for glibc and not for Linux matters, because Clang defines `__gnu_linux__` for musl too |
| Windows with MinGW or MSVC, macOS, Android, FreeBSD, other CPUs | Plain functions |
| A build with `-mavx2` or `-march=native` | Plain functions, which the compiler may vectorize for AVX2 anyway. Its bytes are outside the contract, as stock's are |

`gguf_quant.py objects` reads the machine code. No copy may hold a fused operation. The same check must fail for copies made for x86-64-v3, whose
target has fused operations, and for GCC's object built with `-mfma`. Clang builds its copies without that flag, so they stay clean. With `--plain` it takes compilers for musl and MinGW and finds no copies there. macOS, MSVC, Android and FreeBSD are not tested.

## Workload

Qwen3-1.7B, all 28 layers, BF16 to K types. The input is `Qwen3-1.7B-BF16.gguf`, 3.45 GB, and the importance matrix is
`imatrix_unsloth.dat`, both from `unsloth/Qwen3-1.7B-GGUF` at `d7f544ee`, Apache-2.0. `MODEL` and `MATRIX` in the
[driver](gguf_quant_time.py) hold the SHA-256 checksums. The files lie in `.local/refs`, the matrix as `qwen3-1.7b.imatrix.dat`.

The clock runs from the start of the process to its end: reading, conversion to F32, search, packing, validation and writing.
The driver checks before each run that the whole input is in the page cache. If other programs have driven a part of it out, the driver reads and hashes it again
before the clock starts, up to five times, and the reader prints how often. The kernel may still have to write the output to the disk
when the tool ends. That time does not count.

| Cell, most important first | Threads | Arms | Parts | Role |
|---|---:|---|---:|---|
| `q4_k_m` | 8 | all four | 30 | **Primary** for `lanes-gcc`. The choice of the baseline, and what is left |
| `q4_k_m-matrix`, with the importance matrix | 8 | `stock-gcc`, `lanes-gcc` | 30 | **Primary** |
| `q5_k_m` | 8 | the same | 15 | Another type |
| `q6_k` | 8 | the same | 15 | Another type |
| `q3_k-pure`, every matrix Q3_K | 8 | the same | 10 | **Control**: never calls a function of the patch |
| `q4_k_m-16` | 16 | the same | 10 | Context |

**8 threads and the full model were chosen after a first screen**, which had 14 of the 28 layers and 16 threads. This is the screen, and it is
less favorable: plain C 1.74 times as fast as stock for Q4_K_M, 2.14 times with the matrix, 1.39 times for Q6_K. Two reasons for the
change. With 14 layers and 16 threads the parts of the tool outside the search take a third of stock's time, so even a search that costs
nothing gives only 3.05 times. With 8 threads and the full model that limit is 6.0. And 16 workers leave no core of
this host for other programs, so its limits often reject such a run, as in the [plan for equal logits](llama-batch-plan.md).

## Protocol

- **Blocks.** Each cell has 30 blocks. In a block every arm runs once, in random order, and the ratio of stock's time to an arm's time is one pair.
  The arms of a block share the run of `stock-gcc`, so the comparisons within a cell are not independent of each other. Each of the seeds 11, 29
  and 47 gives the order of ten blocks. The input is the same for all of them.
- **This is fewer than [`record.py`](record.py) asks for**, which has 30 pairs for each seed. There a pair takes milliseconds. Here it is two runs of a
  whole program, 2 to 12 seconds each, and 90 pairs of the two primary cells alone would fill the 45 minutes. The runs also vary little: in the screens the
  slowest and the fastest run of an arm lay at most 2.8% apart. The 95% interval over the 30 pairs decides, for each session by itself.
- **Two link orders** for the primary cells. `build.sh` links the objects of each arm again, with the members of every archive in reverse order, and requires
  the same functions at other places. Of the ten blocks of each seed five run each order. The gain must hold in each order by itself, and the
  reader reports both medians and marks a difference above 3%. The other cells have one order only, so an effect of the layout could hide there.
- **Parts.** Other programs on this host void about one session a minute. So a session runs in [parts](parts.py) of one to three blocks,
  about 20 to 30 seconds. **One comparison spans many parts and several leases of the quiet host.** No pair crosses a part. All limits of
  [`trial.py`](trial.py) hold for each part by itself, and a part is repeated only if the driver rejects it for its host, which it decides
  without looking at a time. The archive counts the rejected ones.
- **The rule for all parts together.** The reader first checks each part. Then it requires 30 pairs for each comparison, each block once, ten per seed,
  five of them in each link order for the primary cells, one SHA-256 for all files, and the same programs and revision in every part.
  [`test_gguf_quant_evidence.py`](test_gguf_quant_evidence.py) fails if a pair is missing or doubled, the split is wrong or a part has another binary. The statistics are the median of the 30 ratios and its 95% bootstrap interval.
- **Time.** A session gets at most 45 minutes of quiet time, rejected parts included. The accepted parts of the first five cells should take 37 minutes, or about 44 with
  one rejection a minute. The cells run in the order of the table. A cell that is not complete by then in both sessions is not measured,
  and the study gives no number for it. The number of pairs is never reduced.
- **Pins** as in the [plan for equal logits](llama-batch-plan.md#protocol): CPUs 0 to 7 and the driver on CPU 12, 16 threads on
  CPUs 0 to 15 and the driver on CPU 31. Hashing runs on a CPU of the workers. The tool starts threads anew for each
  tensor, so their waiting time cannot be read. The CPU time of each run is recorded instead.
- **No stale build.** `build.sh` writes the SHA-256 of itself, the patches, the patched files and every program when it has ended, and `release.sh` adds its own and that
  of `release_build.py` when the machine code has passed. The driver starts no
  part, and no test runs, unless all of these files are still the same. Each part records the list. The reader fails if its sources are not the committed
  ones, a timed program is not in it, or `release.sh` did not make the build.
- Each part copies its programs anew. The driver hashes the model again when its size or date has changed or it has left the page cache.
- **Two sessions**, on different days, at one revision. No outlier is removed. [What counts as another day](#2026-12-24-rules-settled-before-the-first-session-that-counts).

```sh
nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/gguf_quant/release.sh LLAMA
for check in kernel defects objects sanitizer; do python3 -B tests/kernels/gguf_quant.py $check; done
record=.local/results/gguf-quant-files.json
python3 -B tests/kernels/gguf_quant.py files --save $record
python3 -B benchmarks/gguf_quant_time.py --check
# For each session and each cell with its number of parts, in quiet leases. The same command goes on with the missing parts
python3 -B benchmarks/parts.py .local/results/gguf-quant-1/q4_k_m 30 -- python3 -B benchmarks/gguf_quant_time.py q4_k_m
python3 -B benchmarks/gguf_quant_evidence.py --files $record --save .local/results/gguf-quant-{1,2}
```

## Decisions

- **Primary, bytes**: every file has stock's SHA-256. That covers the timed files of the full model, and nine file types with and without the
  matrix, with 1 and 16 threads, from all six programs on a small model cut from it. The programs with the second link order write only the timed files.
- **Primary, time**: the lower end of the 95% interval lies above **1.7** for `lanes-gcc` against `stock-gcc`, for Q4_K_M without and
  with the matrix, in both sessions. In each link order the median must lie above 1.7 too.
- **The baseline**: the whole interval of `stock-clang` lies below 1 in both sessions, so GCC's stock is the stronger one. Otherwise the reader
  stops and the plan changes. This is measured without the matrix only. With it a screen gave 0.86 for `stock-clang`.
- **Losses** of `lanes-gcc` against `stock-gcc`. This rule was set before any official session. In each session the 30 pairs fall into groups. In
  the two primary cells there are six: the first and the second link order, each with the seeds 11, 29 and 47, five pairs in each group. In `q5_k_m`, `q6_k`
  and `q4_k_m-16` there are three: the seeds 11, 29 and 47 in the first link order, ten pairs in each. They have no second order because
  they carry no claim, and halves of five pairs would only make their medians less steady. A group is lost if the median of its pairs is
  below 0.95. **Two lost groups in one session block graduation**, so two of six or two of three. One alone, or one in each session, is listed as an accident, because the place of
  the code in memory can do that. No loss is expected.
- **The control does not block.** The search of Q3_K without a matrix, `make_q3_quants`, is not in lanes. The file type Q3_K_S would hide that,
  because it stores the token embedding as Q6_K. So `q3_k-pure` has `--pure`, with which every matrix is Q3_K, and should stay near 1.0. Its losses are
  listed. The driver proves that it is a control: `build.sh` makes a program, `trap-gcc`, that ends with code 99 as soon as one of the two functions of the
  patch is called. Before the first part it must end so for Q4_K_M, and for `q3_k-pure` it must write the whole file, with the SHA-256 of the timed ones.
- `clones-gcc` supports no claim of the patch. It only shows what is left.
- **Exploratory only**: one thread, Q3_K_M, Clang's build of the patch, a cold disk, and versions with intrinsics. One or a few runs are no claim.
- **Not measured**: other CPUs, Arm, other models, F16 or F32 input, a disk slower than this NVMe drive, and the IQ types. Their time lies in
  other searches, which this patch does not change.

## 2026-12-24: the first session does not count

The first session ran on 2026-12-24 from 07:08 to 07:39 (UTC-8) at revision `fee35e42`. It was stopped after 69 of the 100 parts of the first five cells: all 30 of `q4_k_m`,
all 30 of `q4_k_m-matrix` and 9 of 15 of `q5_k_m`. The host had voided seven more. Its time on the quiet host ended at 07:39. At 08:10 the outcome of the test below stopped it for good, and not its own times:
nobody who took part in this decision had looked at them, and the log of the session holds none. The 69 parts are kept outside the repository, marked as not counting.

**Why.** Its programs were built in this repository's Nix shell. The compilers there add options that a release of llama.cpp does not have: they clear registers before every
return, define signed overflow and keep the frame pointer. Both arms had them, but they need not cost both the same. The rule was set at 07:03, before the first part ran: if the options
move a ratio of stock's time to the patch's time by more than 3%, the session does not count, whichever way the ratio moves.

**The test** ran six blocks for each primary cell and three for each other cell with 8 threads, on [a quarter of the model](gguf-quant-iq-plan.md#workload), with every program built twice. All files were equal. It is exploratory, and
[`hardening.json`](evidence/hardening.json) holds every time:

| Stock's time / the patch's time, 8 threads | GCC, first build | GCC, without the options | Clang, first build | Clang, without the options |
|---|---:|---:|---:|---:|
| Q4_K_M | 2.035 | 2.055, +1.0% | 2.330 | 2.342, +0.5% |
| Q4_K_M with the matrix | 2.508 | 2.512, +0.2% | 2.698 | 2.680, −0.7% |
| Q5_K_M | 1.780 | 1.808, +1.6% | 2.027 | 2.034, +0.3% |
| Q6_K | 1.509 | **1.560, +3.4%** | 1.732 | 1.721, −0.6% |
| Every matrix Q3_K | 1.000 | 1.002, +0.2% | 1.007 | 0.998, −0.8% |

By CPU time in place of wall time, Q6_K with GCC moves by 6.1%, from 1.818 to 1.930, and no other ratio by more than 1.8%.

**So** both sessions run again, with programs from `release.sh`. The 69 parts are not archived and support no number. No cell, arm, limit or rule of this plan changes. The programs of this
test had no option of a release either, so it shows what Nix's options cost, not what Ubuntu's do.

The [IQ study](gguf-quant-iq-plan.md#2026-12-24-the-options-of-the-build) stayed within the 3% and keeps its programs.

## 2026-12-24: rules settled before the first session that counts

An audit of this page found sentences that could be read in two ways, or that nothing checked. This was settled before the first session that counts. No time of the stopped session was used for it.

- **Another day.** The second session starts on a later date in UTC-8 and at least six hours after the last part of the first one. The reader requires both. The page also allowed a restart
  of the host in place of another day. That is dropped, because no record would show it.
- **The 45 minutes.** The archive names a rejected part without its length. So each rejected part counts like the longest accepted part of its cell. The reader adds up accepted and
  rejected parts in the order of the table. A cell counts if it was complete within the 45 minutes in both sessions. If not, or if a cell is not complete at all, the reader gives no number for it, and for no later one. The session does not start a cell before the earlier ones are complete. If a primary cell is late, the claim fails.
- **Losses** are counted for one cell and one arm in one session, never over several cells or arms.
- **All or nothing.** If one primary cell misses its limit in one session, the claim fails as a whole. The page keeps the numbers.
- **The interval** is the one that [`pairs.py`](pairs.py) computes, with its seed and 10,000 resamples. Another program may check it, and does not decide.

## Numbers that guided this plan

All are exploratory, medians of a few runs of the whole tool on the full model. None is evidence. `lanes` and `clones` were built
before a last change to one line that silenced a warning of GCC.

| File type | Threads | Runs | `stock-gcc` | `lanes-gcc` | `clones-gcc` |
|---|---:|---:|---:|---:|---:|
| Q4_K_M | 8 | 3 | 7.002 s | 3.152 s, 2.22 times | 2.501 s, 2.80 times |
| Q4_K_M with the matrix | 8 | 2 | 11.815 s | 4.341 s, 2.72 times | 3.467 s, 3.41 times |
| Q5_K_M | 8 | 2 | 6.384 s | 3.289 s, 1.94 times | 2.731 s, 2.34 times |
| Q6_K | 8 | 2 | 4.881 s | 3.020 s, 1.62 times | 2.232 s, 2.19 times |
| Q3_K_M | 8 | 2 | 4.601 s | 2.830 s, 1.63 times | 2.508 s, 1.83 times |
| Q4_K_M | 1 | 1 | 48.812 s | 17.487 s, 2.79 times | 12.316 s, 3.96 times |
