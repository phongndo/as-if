# llama-quantize: the same file, sooner

[Patch](../benchmarks/gguf_quant/lanes.patch) ·
[Proof](../AsIf/Optimizations/LaneSearch.lean) ·
[Tests](../tests/kernels/gguf_quant.py) ·
[Plan](../benchmarks/gguf-quant-plan.md) ·
[Evidence](../benchmarks/gguf_quant_evidence.py)

```sh
llama-quantize Qwen3-1.7B-BF16.gguf Qwen3-1.7B-Q4_K_M.gguf Q4_K_M 8
```

The 8 is the number of threads. Without it the tool takes one for each hardware thread, and with more threads [the gain is smaller](#speed).

llama.cpp stores a K-quant matrix in groups of 16 or 32 weights, each with its own scale. To find the scale it
tries 16 to 37 candidates per group and keeps the one with the smallest error. This search takes most of
the tool's CPU time. Each error is a sum in index order, and strict floating-point rules forbid any other order, so
the vector units stay almost idle.

The groups do not depend on each other. The patch searches eight groups at once, one per lane of a loop over eight
floats. Each lane does the additions of the scalar search in the same order. So the output file is the **same, byte for
byte**. The user changes nothing: no flag, no other CPU, no new file format.

**Result.** ⟨On the full Qwen3-1.7B with 8 threads, the whole tool is A to B times as fast as the faster stock build
for Q4_K_M, and C to D times with an importance matrix.⟩ The patch is plain C in one file, about 200 added lines, without intrinsics.

**The method is not new.** Unsloth's `gguf_requant.py` computes all groups of a tensor at once in PyTorch, for Q4_K, Q5_K and Q6_K
without an importance matrix, and is tested to give ggml's bytes. This patch brings the method into `llama-quantize` on a CPU,
with an importance matrix and for Q2_K and Q3_K too.

## What the patch does

- `make_qkx_quants_lanes` replaces the calls of `make_qkx2_quants` and `make_qkx3_quants` for Q2_K, Q4_K and Q5_K.
  `make_qx_quants_lanes` replaces the calls of `make_qx_quants` for Q6_K and for Q3_K with a matrix. The scalar
  functions stay for the types that still use them.
- A branch "this candidate is better" becomes a choice per lane. A tie keeps the earlier candidate, as before.
- The scalar search stores the levels of the best candidate. The lanes store its scale and minimum and
  compute the levels once at the end.
- `nearest_int` wraps for values above 4,194,303. A check before each candidate sends all eight groups through the
  original function if one of them has such values.
- Left alone: Q3_K without a matrix (`make_q3_quants`) and the small search over the scales of a block (`make_qp_quants`).
  The [IQ types](#the-iq-types) have a patch of their own.

## Correctness

The contract is equality with stock built with **llama.cpp's own flags**. On x86-64 `ggml-quants.c` gets no flag for the CPU, so there
is no fused multiply-add, and GCC and Clang agree. A user who builds with `CFLAGS=-march=native` already gets other bytes than the
release, because compilers then fuse products. The patch makes no claim for such a build.

**The claim is about files that `llama-quantize` writes.** The tool refuses a model with a NaN or an infinity, and an importance matrix
with one. A test plants a NaN and an infinity in a BF16 matrix and in an F32 norm, and a NaN in the importance matrix. Every program
stops with an error and leaves no usable file. Without the planted value the same command works.

**Direct callers can get other bytes.** A program that calls `ggml_quantize_chunk` or `quantize_q6_K` itself can pass a NaN:

- *A NaN whose payload bits are not zero*, such as `0x7fc12345`. In a class of such inputs many blocks of Q6_K differ from those of stock from the same compiler, more with GCC than with Clang, and with GCC
  most of the Q6_K blocks with an importance matrix. The two stock builds do not agree on these inputs either, but they differ in fewer blocks. So the
  patch adds differences of its own. With the AVX2 copies and Clang, blocks of Q2_K, Q4_K and Q5_K differ too. The reason, by reading only: `nearest_int`
  turns the payload into a level, and which of two NaNs survives an addition depends on the order of the operands. The block test counts and
  prints this class, and does not fail for it.
- *A NaN with the only weight of its group that is not zero.* `make_qx_quants` returns the scale 0 there, and `make_qx_quants_lanes` returns NaN. For a NaN without a
  payload the blocks are still equal in every sampled case. But `make_qx_quants_lanes` is no drop-in for other callers of `make_qx_quants`.

[`LaneSearch.lean`](../AsIf/Optimizations/LaneSearch.lean) proves the idea for any arithmetic, so also for rounded sums, infinities and NaN. Only `clamp_round` is about rational numbers:

| Theorem | Says |
|---|---|
| `lanes_eq` | Every lane ends with the state of the scalar search over its own group |
| `same_candidate` | So it picks the same candidate |
| `search_choose`, `none_better`, `first_wins` | Which one that is: no candidate has a smaller error, and of several with equal errors the first wins. A candidate without a solution is never taken. This is the search of `make_qkx2_quants` and `make_qkx3_quants`. `make_qx_quants` compares products of sums instead, so only the first two theorems speak about it |
| `levels_again` | The levels may be computed again at the end |
| `clamp_round` | The clamp may come before the rounding, for rational numbers |
| `tie_matters` | With `≤` in place of `<` another candidate wins |

[`LaneRange.lean`](../AsIf/Optimizations/LaneRange.lean) covers the check for large values. `nearest_int` wraps above 4,194,303, and the lanes do not. `level_eq`: if the smallest and the largest number of a group are in range, every level of the group is that of the
scalar search. It is about finite numbers and the three calls that make the check. That the rounded operations keep the order of their inputs, and that `nearest_int` rounds to the nearest integer in its range, are its hypotheses.
The second one is [proved from machine code](machine-code.md#quantized-weights) for a copy of the
function, compiled by Clang for x86-64 and AArch64, and `level_word` uses that result. The compiled
search has its own copies, and they are not covered. The start of the search makes no check, and there a level can differ only where the scale is 0, by reading. `wrap_matters` shows that the levels differ if `nearest_int` wraps to a negative number.

**Not proved**: the C. That covers the transpose, the code of the check for large values and the three calls without it, that `nearest_int` rounds as the theorems assume, and that the
compiler keeps lanes apart and fuses nothing. This is tested, with GCC and Clang:

| Check | Covers | Does not cover |
|---|---|---|
| `gguf_quant.py kernel`, `round` | **Every** binary32 number up to 4,194,303 of either sign, for all five ranges of levels | |
| `gguf_quant.py kernel`, `search` | 12,800,000 groups per build against the scalar functions: ties, constants, subnormals, infinities, many kinds of weights | A sample |
| `gguf_quant.py kernel`, `rows` | 447,400 comparisons of a block of 256 weights with GCC and 445,550 with Clang, for each patch: all five types against the stock file, 15 kinds of input, two of them with NaN and one with infinities, 6 kinds of matrix | A sample. NaN with a payload is counted apart |
| `gguf_quant.py defects` | 22 planted errors, all caught in one run | A missing check for large values changes only very few searches, so that path has few samples |
| `gguf_quant.py objects` | The machine code of the AVX2 copies holds no fused operation. The check fails for copies made for x86-64-v3, and for GCC with `-mfma`. Compilers for musl and MinGW get no copies | macOS, MSVC, Android, FreeBSD |
| `gguf_quant.py sanitizer` | The two checks above with a tenth of the draws, with the patched file built to stop at undefined behaviour of C. A signed overflow planted in each function of the patch is reported | A sample. Only what `-fsanitize=undefined` finds. With more draws it may stop at a line of stock, not of the patch: `quantize_row_q2_K_ref` shifts a negative number to the left when a weight is NaN (`ggml-quants.c:943`) |
| `gguf_quant.py files` | Whole files of a small model: nine file types, with and without a matrix, 1 and 16 threads, all programs. One SHA-256 per type. NaN and infinity are refused | One small model |
| Timed sessions | The SHA-256 of every timed file of the full model | One model |

## Speed

⟨Two sessions, on DATE and DATE, at revision R. Rejected: LIST.⟩ Ryzen 9 9950X, whole runs, how many times as fast:

| File type, threads | Stock from GCC, s | Patch | Stock from Clang | Patch and AVX2 clones |
|---|---:|---:|---:|---:|
| Q4_K_M, 8, **primary** | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| Q4_K_M with a matrix, 8, **primary** | ⟨⟩ | ⟨⟩ | | |
| Q5_K_M, 8 | ⟨⟩ | ⟨⟩ | | |
| Q6_K, 8 | ⟨⟩ | ⟨⟩ | | |
| Every matrix Q3_K, 8 | ⟨⟩ | **⟨about 1.0⟩** | | |
| Q4_K_M, 16 | ⟨numbers, or "not measured officially"⟩ | | | |

The programs have the compiler options of a llama.cpp release, that is the defaults of Ubuntu's GCC ([`release_build.py`](../benchmarks/release_build.py)), but come from GCC 16.2. A first session with
the options of Nix's compilers was [stopped and does not count](../benchmarks/gguf-quant-plan.md#2026-12-24-the-first-session-does-not-count), because they change the gain for Q6_K by more than 3%.

Each number is the median of 30 pairs per session, spread over several quiet leases of a shared machine. In the primary cells half of the pairs
run programs that were linked in another order. ⟨The medians of the two orders are A and B, and C and D with a matrix.⟩

**Every matrix as Q3_K without an importance matrix gains nothing.** Its search is not in lanes, and the run never calls a function of the
patch. A program that ends at such a call writes the whole file.

Stock from Clang is slower than stock from GCC, so GCC's build is the baseline. With an importance matrix this rests on an
exploratory run.

**More threads gain less.** The first screen had half of the layers and 16 threads. Q4_K_M gained less there than in later runs with 8 threads
(all exploratory). The search then takes a smaller share of the time, and reading, conversion and writing a larger one.

**Files were in the page cache.** An exploratory run (Q4_K_M, 8 threads, three pairs) evicted the model first and read it from an
NVMe drive. Each run took longer, and the gain was smaller than with the model in memory. With the output
forced to the disk too it was smaller again. On a slower disk reading can dominate, and then the patch saves little.

**What is left.** ggml-base has no code for special CPUs. One attribute on the two functions, `target_clones("default", "avx2")`, gives
⟨F⟩ times instead of ⟨A⟩, with the same bytes. It works on Linux with glibc only. Everywhere else the build gets the plain functions. An exploratory
version of about 800 lines with intrinsics was clearly faster than plain C with AVX2, and faster again with AVX-512
(Q4_K_M, 8 threads, three runs each).

## The IQ types

[Patch](../benchmarks/gguf_quant/iq/lanes.patch) ·
[Tests](../tests/kernels/gguf_quant_iq.py) ·
[Plan](../benchmarks/gguf-quant-iq-plan.md)

The IQ2 and IQ3 types store a group of 8 or 4 weights as one point of a fixed table. For each block of 16 or 32 weights the tool tries 13 to 31
scales. If a group does not land on a point of the table, it computes the distance to a list of neighbours, one after the other. A second patch, on top of the first, puts
**eight scales into eight lanes**. Again every lane does the additions of the scalar search in the same order, and the file is the same, byte for byte.

**Result.** With an importance matrix and 8 threads the whole tool wrote the same file more than twice as fast for IQ3_XXS and IQ3_S. The baseline is stock **with the first patch and its AVX2 copies**, because an IQ file holds
K-quant matrices too. Plain stock was not timed here. Seconds, and how many times as fast, in session 1 and session 2:

| File type, a quarter of Qwen3-1.7B | Baseline, s | Plain C | With AVX2 copies |
|---|---:|---:|---:|
| IQ3_XXS, **primary** | 8.93, 8.96 | 2.091, 2.090 | 2.701, 2.699 |
| IQ3_S, **primary** | 6.57, 6.60 | 2.109, 2.107 | 2.794, 2.787 |
| IQ2_S, secondary | 6.34, 6.37 | 1.496, 1.492 | 2.048, 2.041 |

In the primary cells the lower ends of all 95% intervals are at least 2.087 in plain C and 2.695 with the copies. The [plan](../benchmarks/gguf-quant-iq-plan.md) asked for more than 1.5 and 2.0. **IQ2_S in plain C stays below 1.5**; it had no limit to pass.
IQ2_XS and IQ2_XXS gain less and are **not claimed**: there is only one exploratory run each on the full model. The patch changes their code too, with the same bytes.

Each number is the median of 30 pairs at revision `e656b3d7`. The two link orders of a primary cell differ by at most 0.3%. The sessions, in UTC-8, each in two leases of the quiet host:

| Session | Lease | Parts |
|---|---|---:|
| 1, 2026-12-23 | 22:24 to 22:38 and 23:21 to 23:30 | 26 and 19 |
| 2, 2026-12-24 | 16:00 to 16:23 and 17:00 to 17:01 | 42 and 3 |

One try was excluded, part 13 of IQ3_XXS in session 2: another process kept one CPU busy for 0.84 of a window, and 0.7 is the limit. It kept no times, and the part ran again.
[`gguf_quant_evidence.py --iq`](../benchmarks/gguf_quant_evidence.py) computes the first table and the bounds from the archives. These also hold the time of every part and the reason of the exclusion.

The programs of this study have options that Nix's compilers add and a release does not have. They make the gains smaller: without them all six
ratios of an [exploratory test](../benchmarks/gguf-quant-iq-plan.md#2026-12-24-the-options-of-the-build) were larger, by 0.6% to 2.6%.

What it does:

- Scales whose rounded group is the same point, up to eight in a row, share one list of neighbours. The distances of all eight to one neighbour are computed at once.
- The errors `w*(scale*q - x)²` of each weight are the same for all neighbours with the level `q`. They are computed once per group and looked up.
- "This neighbour is nearer" becomes a mask. A tie keeps the earlier neighbour, as before.
- The best scale is still chosen by the scalar loop, in the same order.
- The cache of llama.cpp's pull request 31910 is not needed any more, and five copies of the code that splits off the signs become one function. The patch adds 242 lines
  and removes 386, blank ones not counted.
- **That stock with its cache writes the same bytes rests on the margin of that cache.** It takes a winner in binary64 without the exact search only if every other score is worse by more than a tolerance.
  [`exact_winner`](../real/AsIfReal/NeighbourCache.lean) proves that this tolerance is larger than all rounding errors together, so the exact search, which the patch always does, ends at the same neighbour. `skip_same` covers the scales that stock
  leaves out because they repeat the one before. By reading only: the link to the C code, that its bounds of 2^100 exclude overflow, that two products are exact in binary64, and that the computed tolerance is off by at most 2^-30 of its size, which the theorem allows.

**Correctness.** `lanes_eq` and `same_candidate` of [`LaneSearch.lean`](../AsIf/Optimizations/LaneSearch.lean) hold here too, with a scale as the lane and a neighbour as the candidate.
The theorem speaks about that search for any arithmetic. It does not speak about the lookup of the errors, the shared lists or the C. These are tested, with GCC and Clang:

| Check | Covers | Does not cover |
|---|---|---|
| `gguf_quant_iq.py kernel --seeds 1 --rounds 40` | Blocks of 256 weights against the stock file, for each build: five types, 16 kinds of input, seven kinds of importance. Where stock stops with an error, the patch stops too | A sample |
| `gguf_quant_iq.py defects --rounds 40` | 22 planted errors, all caught: 21 by other bytes, one because the program crashes | Other errors |
| `gguf_quant_iq.py sanitizer` | The first check with half of the draws, with the patched file built to stop at undefined behaviour of C. A signed overflow planted in each function of the patch is reported | A sample. Only what `-fsanitize=undefined` finds |
| `gguf_quant_iq.py objects` | The AVX2 copies hold no fused operation | As above |
| `gguf_quant_iq.py files` | Whole files of a small model (one layer and 4,096 rows of the embedding): 11 file types with a matrix and two of them also without, 1 and 16 threads, ten programs. One SHA-256 for each of the 13 | Other models |

**Two early checks were wrong, and showed a pass.** In one a compiler had failed and stock was compared with itself. In the other the inputs had changed, and stock's old results were
still in a cache. Now no check starts unless the programs are those that the build wrote last, differ from each other, and hold the functions of the patch only where they should.

**Not in the patch**: IQ1 and IQ4, which have other searches, and the setup of the neighbour tables. The setup depends on the C library's `qsort` and runs once per type.

## Limits

- One machine and one model. The gain shrinks where the search is a smaller part of the time: slow disks, many threads, and types with a cheap search.
- One thread, Q3_K_M and Clang's build of the patch have exploratory times only.
- No Arm measurement. On AArch64 compilers fuse products by default, so stock's bytes depend on the compiler there, and the contract above
  does not apply as it stands.
- The numbers above say nothing about the IQ types. They spend their time in [other searches](#the-iq-types).

## Prior work

- Unsloth's [`gguf_requant.py`](https://github.com/unslothai/unsloth) (pull requests 22910 and 22929): the same method in PyTorch, with equal bytes.
- llama.cpp [pull request 31201](https://github.com/ggml-org/llama.cpp/pull/31201) sums IQ4 candidates in lanes, in order, as plain C loops.
  Candidates are independent there. In the K-quant search each depends on the best one so far, so lanes must be groups.
- llama.cpp [31910](https://github.com/ggml-org/llama.cpp/pull/31910) caches the neighbour search of IQ2 with equal bytes. [31210](https://github.com/ggml-org/llama.cpp/pull/31210), closed,
  and [33679](https://github.com/ggml-org/llama.cpp/pull/33679), open, are Arm code for row quantization.
- For the IQ types a search on 2026-12-23 found no open pull request that makes the neighbour search faster with equal bytes. Pull request
  [35058](https://github.com/ggml-org/llama.cpp/pull/35058), of 2026-12-18 and open on 2026-12-23, changes the scales of IQ3_XXS and IQ3_S with an importance matrix in the same file, and so
  the bytes. If it is merged, this patch must be made and tested again on top of it. ik_llama.cpp has quantization on an NVIDIA GPU with equal bytes for
  other IQ types of its own (pull requests 2572 and 2671).
- ik_llama.cpp, candle and gguf-py have no faster K-quant search with equal bytes that a search of their code and pull requests found.
  That does not show that there is none.

## Path upstream

One pull request with `lanes.patch`. It follows the style of 31201: plain C loops, no intrinsics, equal bytes. The test is a comparison of
checksums that a reviewer can repeat. Nothing has been posted. Every step needs the maintainer's approval.
