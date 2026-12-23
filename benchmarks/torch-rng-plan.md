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
