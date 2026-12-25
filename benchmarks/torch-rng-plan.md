# PyTorch's random fills on the CPU: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided it
and are not evidence.

**Question.** PyTorch's CPU kernels for `uniform_`, `normal_`, `random_` and `bernoulli_` call the
Mersenne Twister once per number. The [patch](pytorch/block_random.patch) and its
[new header](pytorch/BlockRandom.h) take whole blocks of the same stream. The numbers and the
generator state stay the same. How much time does that save in single fills and in building a model?

## Builds

The unmodified PyTorch 2.16.0 wheel for x86-64 without CUDA. [`build-rng.sh`](pytorch/build-rng.sh)
patches a copy of the wheel's own headers and compiles the kernels with GCC 14 and PyTorch's flags as a
module. Both arms run in one process behind PyTorch's dispatcher. The module only switches
the kernel pointers that the dispatcher keeps.

The build script writes the hashes of its sources and modules last. The driver refuses to run if a file
no longer has its hash, and each part records them. The reader fails unless the timed copies are the
modules of that build and the build is of the committed sources.

| Arm | Meaning |
|---|---|
| `stock` | The kernels of the wheel, built with GCC 13.3 |
| `block` | The patched kernels |

| Cells | `stock` | `block` |
|---|---|---|
| `avx2` | AVX2 | AVX2 |
| `avx512` | AVX2 | AVX-512 |
| `default` | SSE2 | SSE2 |

The wheel has no AVX-512 kernels for these functions and runs AVX2 on such CPUs. So AVX2 is the
**strongest baseline** with this stream. Other generators (NumPy's PCG64, SFMT, MKL) give other
numbers and are context only.

## Workloads

One thread, 70 workloads:

- **`avx2-llama`, `avx512-llama`**: `LlamaForCausalLM(config)` from Transformers 5.27.1 with 35.4 million
  binary32 parameters (6 layers, 512 wide, 32,000 words). It fills each weight twice, in `torch.nn` and in Transformers.
- `avx2-llama-bf16` with 4 layers in BF16, and `avx2-encoder`: twelve encoder layers of `torch.nn` alone.
- `avx2-products` is the loop of [issue 22414](https://github.com/pytorch/pytorch/issues/22414).
  `avx2-batches` is an augmentation loop.
- `avx2-none`: a control without random numbers. Before each part the driver runs every workload on kernels
  that only raise an error. A workload that finishes never reaches the changed code. The reader requires that this is
  so for `avx2-none` and for no other.
- Fills of 10^6 numbers in nine kinds, and of 1, 8, 16, 100, 624, 1,000 and 10,000 numbers in three.

**What the patch leaves alone**: rows of fewer than 16 numbers and rows with a stride use the
scalar code, `normal_` below 16 numbers the wheel's own path. The transform of `normal_` to
binary64 calls the scalar `log`, `sin` and `cos` as before, and that is most of its time.

## Protocol

As in the [plan for `fmod`](frem-plan.md): paired blocks, 30 per comparison, two link orders,
three seeds, a fresh copy of the module for each seed, sessions on CPU 11 and then CPU 14 at one
revision. Every number and the generator state are compared after each measurement, for programs by
the bytes of all parameters.

A session runs in 18 [parts](parts.py). A part holds whole comparisons with all three seeds in one link
order, and all limits hold for each part by itself. A part is repeated only if the driver rejects it
for its host, which it decides without looking at a time. The archive counts each rejection.

## Decisions

- **Primary**: `avx2-llama`. It counts if the 95% interval of all 12 cells lies above 1.5.
- A cell is a loss if its median is below 0.95. All are listed.
- A workload **blocks** graduation if at least two of its six cells (two link orders, three seeds) in one
  session are losses. The patch then changes, with a new plan and new sessions. One such cell in a session
  is listed as an accident. This also holds for the sizes at which the patch can only lose.
- A loss in the control is listed and does not block, since both arms run the same code there.
- **Expected losses**: single calls of `random_` with 1, 8 or 16 numbers may lose up to 5%.
- Workloads in which either arm differs by more than 1.25 times between its twelve cells are
  listed, whichever arm it favors.

## Not measured in sessions

- **Threads.** The patch also splits fills of more than 262,144 numbers (65,536 for `normal_`) over threads.
  The session library pins one CPU. The study gives no numbers for threads.
- Intel, Arm and Apple CPUs, and builds of PyTorch itself.

## Version 2

Written on 2026-12-24, after the two sessions of version 1 and before any of version 2. All above was the plan of version 1. What
this section does not change holds for version 2 too.

**What the audit found.** An independent audit ran version 1 against the wheel after its sessions:

1. A child of `fork()` waits forever for a large fill if its parent has used PyTorch's threads. With the wheel it returns.
2. `torch.set_flush_denormal` belongs to one thread, so a fill with several threads can return other subnormal numbers.
3. `uniform_` in binary32 loses the error for a range that is just too wide.
4. In a build with the macro `FBCODE_CAFFE2`, `random_(from, to)` takes two words for other ranges. The header of the patch had the limit
   of the public wheels as a second constant, so it would give other numbers there. The wheel is not touched.
5. The documented build command fails in the repository's own shell, whose compiler is Clang.
6. The tests had gaps. `inputs` gave `normal_` only three quarters of the 2^24 values as first uniform and three quarters as second one. No test
   used uint16, uint32 or uint64, a cached second normal in binary32, or `bernoulli_(1)` on the largest draw.

**What changed.**

- The threads are gone, and with them the jump. A fill runs on the calling thread, as in the wheel.
- Each kernel keeps its serial function with all its checks. Rows that are short or have a stride still run it.
- `random_`, `bernoulli_` and `uniform_` with fewer than 16 numbers go straight to the serial loop.
- The header asks PyTorch's own distribution how many words a number takes. A test compares builds with the macro.
- The tests cover all points, each with a planted error, and also run crafted states through the serial functions.
- The kernels are compiled with the flags that the wheel names for itself. The options that Nix's compiler adds are taken back, and
  `log` is the version of the C library that the wheel links. [`plain.py`](pytorch/plain.py) compares the finished modules with the wheel's kernels.
  The build script takes GCC 13 from the flake, since the wheel is built with GCC 13.3.
  Version 1 had none of this.
- **What is timed.** The compiler is `g++ (GCC) 13.5.0`. The finished modules are `rng.so` with the SHA-256
  `b64b627b19c9d994540d228c4d8d3f44d0ec8eb31f7317758cf5133174bd26ac` and `rng-alt.so` with
  `41324241cd0f9b1566bd44e1998f3ff9a51e24f1144f24d588fb7e7836e9e629`. The wheel's `libtorch_cpu.so` has
  `a5c589a3f16b1784c8b340f1a94b1568da1342c88cf0badf94a07356c1f016e0`. The reader refuses sessions with anything else.
- **How near the builds are.** Before the sessions we compared loops of PyTorch's unpatched source, built here, with the same loops in the
  wheel. Nearly all opcodes and most whole instructions are the same, and with GCC 14 clearly fewer were. This looked at equal instructions
  without their order, and no loop is equal as a whole. The loop of `normal_` for
  16 or more numbers (`normal_fill`), on which the primary workload mostly runs, was **not compared**, because the compiler puts it inside `normal_kernel`.
  No record of this comparison is kept here, so nothing rests on it.
- **A second baseline.** `stock` is the unmodified wheel in both versions. Version 2 is also timed against `unpatched`: PyTorch's own source,
  compiled as the patched kernels are and linked into the same module. Every decision holds against each baseline by itself.
  The headline of each workload is its gain against the baseline where the median of its twelve runs is smaller. The other gain stands beside it.

  | Cells | `stock` | `unpatched` | `block` |
  |---|---|---|---|
  | `avx2` | AVX2 | AVX2 | AVX2 |
  | `avx512` | AVX2 | AVX2 | AVX-512 |
  | `default` | SSE2 | SSE2 | SSE2 |

  In the `avx512` cells only the patch runs AVX-512, so their gain comes from the wider vectors as well as from the blocks. The `avx2` cells alone
  show what the blocks give.
- **Shared code of the arms.** The linker keeps one copy of an inline function that several arms have. None of these functions handles numbers in
  a loop. Each patched kernel calls two of them, `get_generator_or_default` and `mutex::lock`, where the compiler put them inline in the unpatched
  one. That costs the patch a few instructions for each call and can matter only for the smallest fills.

**The first sessions stay** in the archives `torch-rng-11` and `torch-rng-14`, as sessions of version 1. The reader checks
them against the hashes of its sources, which are in the repository at `e2eff6ce`. The new archives are `torch-rng2-11` and `torch-rng2-14`.
The reader applies the same decisions to both versions and never mixes their runs.

**The same as before**: the 70 workloads, the seeds, the two link orders, the two CPUs, the primary workload and its limit of 1.5, and the rule that a
workload blocks if at least two of its six cells in one session are below 0.95. With two baselines a session has 36 parts instead of 18.

**A rehearsal before the sessions.** The four parts of the workload `avx2-encoder` run once on each of the two CPUs with 30 blocks, only to see that real parts pass the
archive and the reader. We do not look at their times. They belong to no session and decide nothing. The rehearsal found a fault: the reader refused a second session
that began in the second in which the first one ended. It takes one now, so it does not see an overlap of less than one second. The sessions therefore start at least
three seconds apart.

**How the two limits were picked.** Both were fixed on 2026-12-24, before any session of version 2, after one exploratory run on this machine (CPU 11). It is no
evidence for the claim. [The results](evidence/torch-rng2-limits.json) are kept, and a unit test compares them with the numbers here. Its rule was written before it: a limit is the smallest size from which the blocks keep at least 0.95 times the speed
of the faster baseline in one of two rounds, for all types and all three instruction sets. The 228 cells were `normal_` of 16, 24, 32, 48 and 64 numbers in four types, and
`uniform_`, `random_` and `bernoulli_` of 1, 4, 8, 16, 24, 32 and 64 numbers in eight kinds, with SSE2, AVX2 and AVX-512.

- The rule gave 16 for `normal_`. It was 32 before.
- For the other fills it would have allowed 1. **We did not take that** and kept 16, the value from before the run. With one number the blocks stood just
  above the line and were slower than the serial loop in 21 of 24 cells. From 16 numbers on they were slower in both rounds in none.

What the caution costs below 16. Speed against the faster baseline, the lower of two rounds, over the three instruction sets:

| Fill | 1 number: serial, as chosen | blocks | 4 numbers: serial, as chosen | blocks | 8 numbers: serial, as chosen | blocks |
|---|---|---|---|---|---|---|
| `uniform_(-1, 1)` float32 | 0.99 to 1.00 | 0.98 to 0.99 | 0.99 | 0.99 to 1.00 | 0.99 | 1.01 to 1.02 |
| `uniform_(-1, 1)` bfloat16 | 0.99 to 1.00 | 0.98 to 0.99 | 0.99 | 0.98 to 0.99 | 0.99 | 1.00 |
| `uniform_(-1, 1)` float64 | 0.99 to 1.00 | 0.97 to 0.98 | 0.98 to 0.99 | 0.99 to 1.00 | 0.98 to 1.00 | 1.00 to 1.02 |
| `random_(0, 100)` int64 | 0.98 to 0.99 | 0.96 to 0.98 | 0.98 to 0.99 | 0.97 to 0.99 | 0.98 to 0.99 | 0.98 to 1.00 |
| `random_(0, 100)` uint8 | 0.98 to 0.99 | 0.96 to 0.97 | 0.98 to 0.99 | 0.96 to 0.98 | 0.98 to 0.99 | 0.97 to 0.99 |
| `random_()` int64 | 0.96 to 0.99 | 0.95 to 0.97 | 0.97 to 0.99 | 0.98 to 0.99 | 0.97 to 0.99 | 0.99 to 1.01 |
| `random_()` int32 | 0.98 to 0.99 | 0.98 to 1.00 | 0.98 to 0.99 | 0.99 to 1.01 | 0.98 to 0.99 | 1.00 to 1.02 |
| `bernoulli_(0.1)` float32 | 0.99 | 0.98 to 1.00 | 0.99 | 1.00 to 1.02 | 0.99 | 1.03 to 1.04 |

Where the blocks were below the faster baseline from 16 numbers on, by the size of the call, again the lower of two rounds:

| Fill | Instructions | Blocks, as chosen | Serial loop | Unpatched source |
|---|---|---|---|---|
| `normal_(0, 0.02)` float16 | SSE2 | 16: 0.998 | 16: 0.989 | 16: 1.000 |
| `normal_(0, 0.02)` float64 | SSE2 | 16: 0.954, 24: 0.963, 32: 0.947, 48: 0.971, 64: 0.979 | 16: 0.960, 24: 0.958, 32: 0.936, 48: 0.933, 64: 0.934 | 16: 0.956, 24: 0.941, 32: 0.931, 48: 0.929, 64: 0.931 |
| `normal_(0, 0.02)` float64 | AVX2 | 16: 0.987, 24: 0.973, 32: 0.963, 48: 0.985, 64: 0.998 | 16: 0.943, 24: 0.925, 32: 0.905, 48: 0.907, 64: 0.912 | 16: 0.957, 24: 0.925, 32: 0.915, 48: 0.919, 64: 0.921 |
| `normal_(0, 0.02)` float64 | AVX-512 | 16: 0.997, 24: 0.975, 32: 0.972 | 16: 0.950, 24: 0.922, 32: 0.909 | 16: 0.964, 24: 0.928, 32: 0.912 |
| `random_(0, 100)` int64 | AVX2 | 16: 0.994 | 16: 0.983 | 16: 1.000 |
| `random_(0, 100)` uint8 | AVX2 | 16: 0.987 | 16: 0.975 | 16: 1.000 |
| `random_(0, 100)` uint8 | AVX-512 | 16: 0.983, 24: 0.993 | 16: 0.981, 24: 0.982 | 16: 1.000, 24: 1.000 |

The cells for binary64 are doubtful. In longer runs at the same time (`longer` in the record) PyTorch's own source took as long as the wheel for 16 numbers.

In its cells for AVX-512 the run had PyTorch's source compiled for AVX-512, which PyTorch does not register and the sessions do not time. It had
0.81 to 0.96 of the faster baseline's speed in `normal_` and 0.98 to 1.00 in the other fills.

**Workloads that chose a limit.** Fourteen of the 70 make the calls of these cells: `uniform-f32` and `randint-i64` of 1, 8 and 16 numbers and `normal-f32` of 16, each with AVX2 and
AVX-512 (`randint-i64` with a range of 1,000 instead of 100). They still block if they lose. But whatever they show, **they do not confirm that a limit was right**, and the reader marks them.

**Known small loss.** `normal_` of 16 numbers was up to 4% slower in version 1, in every run. In the exploratory run version 2 was slower than the
faster baseline there only in binary64 and, barely, in binary16 with SSE2.

**Expected losses**: calls of 1 to 16 numbers, of every kind, may lose up to 5%, because another compiler built that loop or, against `unpatched`, perhaps
because of the two calls named above. This takes the place of the sentence for version 1, which named only `random_` with 1, 8 or 16 numbers. It is no exception: an expected loss below 0.95 still blocks, by the same rule.

**If a workload blocks**, the rule in the [benchmark protocol](README.md#after-a-refusal) holds: at most one attempt with a changed program.
