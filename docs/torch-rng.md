# PyTorch's random fills on the CPU, in blocks

[Header](../benchmarks/pytorch/BlockRandom.h) ·
[Patch](../benchmarks/pytorch/block_random.patch) ·
[Proof](../AsIf/Optimizations/Twist.lean) ·
[Tests](../tests/kernels/torch_rng.py) ·
[Plan](../benchmarks/torch-rng-plan.md) ·
[Evidence](../benchmarks/torch_rng_evidence.py)

```python
model = LlamaForCausalLM(config)  # most of this time is random numbers
```

The tested CPU paths for `uniform_`, `normal_`, `random_` and `bernoulli_`
draw from PyTorch's Mersenne Twister. The original loop calls the
generator for individual draws. A draw can consume one or two 32-bit
words, depending on the distribution, type and build.

The stream does not have to change for that to end. The generator makes its state in blocks of 624 words
anyway. The patch takes whole blocks:

```c
refresh(state);                               // 624 words, in vectors
for (i = 0; i < 624; ++i)
  out[i] = scale(convert(temper(state[i])));  // plain loops, in vectors
```

The tests compare the output bits and generator state after each call. We found
no differences in either for the tested sequences. Error checks have a separate
scope. With a NaN mean, NumPy can see a change to a floating-point exception flag
and raise an exception around `normal_`. See [correctness](#correctness).

**This is version 2.** An independent audit found [three faults](#three-faults-of-version-1) in version 1, one of them a program that
hangs. Version 2 fills on the calling thread and restores the missing
range check. In [two sessions](#speed), it built the small model
**2.404–2.451× as fast** as the original AVX2 kernels compiled the same
way and 2.592–2.667× as fast as the wheel. Both matched builds are
modules loaded alongside the wheel. This measures model construction.
It says nothing about inference or training throughput.

The tested release build preserved the NaN bits and states restored by `set_state`. The sanitizer build can change NaN signs, as described below. One case has no defined result:
PyTorch accepts a state whose counters point past the end of its 624 words, and then reads past them. That is
from its source, and we did not run it.

**Superseded version 1.** Against the wheel on one thread,
`LlamaForCausalLM(config)` with 35.4 million parameters took 77–81 ms
instead of 210–219. The ratios were 2.63–2.80 with AVX2 and 3.53–3.68
with the new AVX-512 kernels.
Four layers in BF16 gain 3.13–3.20 times, twelve encoder layers of `torch.nn` 2.48–2.61, and the loop of [issue 22414](https://github.com/pytorch/pytorch/issues/22414) 1.93–1.96. In none of the 840 runs is the speed below 0.95 times
PyTorch's, the limit of the plan. Calls for 1 to 16 numbers gain nothing, and some kinds are up to 4% slower: `normal_` of 16 numbers is slower in every run.

## What the patch does

- **Refresh.** The first loop reads words ahead of the one it writes, at any vector width. The second
  reads 227 words behind, so up to 227 lanes are safe and 228 are not.
- **Conversion.** The expressions are those of PyTorch's `TransformationHelper.h`.
  [`BlockRandomFromTo`](../benchmarks/pytorch/BlockRandom.h) asks the
  distribution how many words it consumes. When it consumes one and
  the range fits in 32 bits, the kernel computes the remainder by
  multiplication, as Granlund and Montgomery describe. `bernoulli_` compares integers
  instead of doubles.
- **`normal_`** fills 2,048 uniforms at a time and transforms them while they are in the first cache. The
  transform is PyTorch's own. For AVX-512 the patch adds the same operations on 16 lanes.
- **Short and strided rows** run PyTorch's own serial function, which each patched kernel keeps. So does a whole fill of fewer
  than 16 numbers.
- **Arguments that are not finite.** `normal_` then takes PyTorch's own path. With a finite mean and standard deviation no
  result is NaN: `1 - u` lies between 2^-24 and 1 (2^-53 in binary64), so its logarithm is finite and not positive, and a product
  that overflows stays infinite when a finite mean is added. In binary32 the tests confirm it for all 2^24 values of `u`.

PyTorch registers no AVX-512 kernels for these functions, so a CPU with AVX-512 runs the AVX2 ones. The
new AVX-512 kernels return the AVX2 results. They need a registration that PyTorch does not have today. Their gain comes from
the wider vectors as well as from the blocks. The AVX2 times alone show what the blocks give.

## Correctness

The [Lean proof](../AsIf/Optimizations/Twist.lean) covers three steps. A vector step of the refresh equals its serial
steps, at any width in the first loop and up to 227 in the second (`twist_low`, `twist_high`), and 228 fails
(`sharp`). For a 32-bit input and a positive divisor `d`,
`mod_correct` requires a shift `l` with `d ≤ 2^l < 2d`.
For divisors from 1 to 2^32 − 1 the multiplier fits the 32 bits used in
C++ (`magic_fits`). For a larger divisor it can be exactly 2^32.

The jump lemmas (`jump`, `jump_state`) for version 1 assume a
polynomial relation on the stream and the corresponding remainder
identity for the jump distance. **Version 2 does not jump.**

Not proved: the C++ and the conversions to floating point. Both are tested against the wheel's own kernels, in one process:

| Check, for SSE2, AVX2 and AVX-512 | Covers | Does not cover |
|---|---|---|
| `torch_rng.py calls` | 3,000 drawn sequences of calls: ten types, three more for `random_(from, to)`, sizes up to 10^7, offsets, strides, transposes, ranges with subnormals and clamps. Then 1,500 generator states whose next numbers lie at a limit, each in blocks and with a stride | It is a sample |
| `calls`, last steps | `normal_` with 13 pairs of NaN, infinite and huge arguments, in four types, also from states whose words are zero in many places: 7,800 calls. 2,000 restored states, with and without a cached second normal, whose two counters do not fit together. Tensors at odd addresses. `random_(from, to)` with narrow and wide ranges at both ends, in the middle and around zero of 13 types | Other pairs. States that point past the end |
| `inputs` | All 2^24 values of a 24-bit draw for `uniform_` in four ranges, and all of them both as first and as second uniform of `normal_`, in binary32, BF16 and binary16. The test counts them. No result is NaN | Not all pairs of two draws. Doubles are sampled |
| `refused` | Error type, message, generator state and memory for arguments at and past each limit, in 14 types, also for empty tensors | Warnings are not compared |
| `fork` | Children of a process that used its threads draw 10 to 10^6 numbers in five ways and must return | Other libraries' threads |
| `flush` | `torch.set_flush_denormal` on and off, set before and after the threads start. One expected difference: an exception flag that NumPy reports after `normal_` with a NaN mean | Other exception flags |
| `threads` | Two Python threads draw from one generator, 6,000 calls in five ways. Each call gets numbers that lie side by side in the stream, none comes twice or is left out | More threads |
| `macro` | `calls` and `refused` in builds with `FBCODE_CAFFE2`, where `random_(from, to)` takes two words for other ranges, against PyTorch's own source built the same way | The macro is set in one header only |
| `own` | `calls` against PyTorch's unpatched source, compiled the same way into a module of its own. Where the linker keeps one copy of a function for several kernels, its name must be on a list in the test. A build without inlining has others, and the test must find them | The list is made by hand |
| `sanitize` | `calls` on a build with ASan and UBSan, bit for bit against a module of PyTorch's unpatched source with the same options. A planted overflow and a planted read past the end, which change no result, are both reported | The wheel itself has no sanitizer |
| `defects` | 8 planted errors in the serial functions and 29 in the blocks or the choice between them, each caught by the suite named with it | Other errors may pass |

These tests need the wheel, so CI does not run them. CI checks the proof and the archived sessions.

The [draw test](../tests/kernels/torch_rng.py) checks the two inputs
of `normal_` separately. It records which 24-bit values occur in
each position across two layouts with standard deviations 1 and 0.02.
Coverage is pooled across the layouts. It does not cover all 2^48
pairs or all draws for each parameter choice.

**The bits of a NaN.** In our build `normal_` gives the wheel's NaNs bit for bit for the pairs of arguments that we tried. The function `infinite` of the [test](../tests/kernels/torch_rng.py)
lists them. Another build may give others. With the options of the sanitizers and SSE2, `normal_` with a NaN mean and an infinite `std` gives some NaNs the other sign, and PyTorch's unpatched source,
in a module of its own, gives them the same sign as the patch.

**A gap that the defects found.** A limit of `bernoulli_` rounded down instead of up passed every random
call, because only one draw in 2^53 shows it. The crafted states are there for that reason. A missing check of `std` in `normal_` also passed until
the test had states with many zeros: with an infinite `std` only a uniform of exactly 0 gives a NaN, and a seeded draw of 24 bits is 0 once in 2^24.

**A trap for the patch.** A first form had the vector refresh as a member of the generator's class. The linker
then keeps one copy for all CPU capabilities. The AVX2 kernels ran the SSE2 copy, and only the timing showed it. In
another link order the SSE2 kernels would have run AVX2 code. The header keeps everything in a namespace per
capability.

### Three faults of version 1

Version 1 split large fills over PyTorch's threads. The audit ran it against the wheel. Its logs are not archived here.

1. **A child process could hang.** If a program had used PyTorch's threads and then called `fork()`, a child that filled a large tensor with
   random numbers waited forever. With the wheel it returns, because the fill is serial.
2. **Other numbers with threads and flushed subnormals.** `torch.set_flush_denormal` belongs to one thread. If it differed between the
   threads, a range with subnormal numbers, such as `uniform_(0, 1e-309)`, gave other numbers than the serial fill.
3. **A lost error.** `uniform_` in binary32 raises an error if `to - from` does not fit into the type. For ranges just above that limit
   version 1 returned numbers and moved the generator.

The audit found two more points that do not touch the public wheel. In builds with the macro `FBCODE_CAFFE2` version 1 would have given other numbers for `random_(from, to)`
with a range of 2^28 or more, because its header had that limit as a constant of its own. And its tests had gaps: `inputs` gave `normal_` only three
quarters of the 2^24 values as first uniform, and three of five errors that the audit planted in the serial functions passed `calls`.
They also drew no `uint16`, `uint32` or `uint64`, and reached the ends of the other integer types only by chance. The new step for
these ranges finds no difference in version 1's timed module either.

Version 2 has no threads, which removes the first two faults, and asks PyTorch's own distribution for the limit. All of these points now have tests. A program that wants large fills on several threads gets
none from this patch.

### Checks of the old path

What else could a faster path skip? We read each step of PyTorch 2.16.0 between the operator and the last number:

| Step of the serial path | In version 2 |
|---|---|
| The operator checks bounds, order, NaN, `std >= 0` and `0 <= p <= 1`, warns, and returns at once for an empty tensor | Runs before the kernel, unchanged |
| `uniform_real_distribution` checks the range again, in the type of the sums | Kept, before the first draw. Version 1 had lost it. It can fire only in binary32 and complex64. For an empty tensor the wheel does not check either |
| `bernoulli_distribution` checks `p` for each number | Checked once for each row. The operator refuses the same values first |
| `normal_distribution` checks `std` and keeps every second normal in the generator | Only for fewer than 16 numbers or a stride, where the code is the old one. From 16 numbers on, PyTorch neither reads nor clears that number, and neither does the patch |
| The integer distributions | Have no check |
| `cpu_serial_kernel` asserts one output and no casts | The same assertions |
| The generator's lock, its seed and the order of these steps | Unchanged |

**Fused products.** The wheel's AVX2 kernels fuse `x * (to - from) + from` and its SSE2 kernels do not, so the two
already differ in the last bits. Each patched kernel follows the wheel's kernel of the same capability.
That depends on the compiler. The tests used GCC 13.5 against a wheel from GCC 13.3, with the flags that the wheel names for itself.

## Speed

### Version 2

The [CPU 11](../benchmarks/evidence/torch-rng2-11.tar.gz) and
[CPU 14](../benchmarks/evidence/torch-rng2-14.tar.gz) sessions ran on one
Ryzen 9 9950X on 2026-12-24 at `60e55d58c43f3dfe7fb083c323487ff6144705c1`.
The [reader](../benchmarks/torch_rng_evidence.py) checks 1,680 runs of
30 paired blocks across 70 workloads. It found no blocking losses. CPU 14
repeated part 23 after the host check detected competing work.

The table gives the range of the twelve median speed ratios for each baseline.
The first baseline is the unmodified PyTorch source compiled with GCC 13.5 and
linked into the same module as the patch. It gave the smaller median gain on
each of these workloads. The second is the PyTorch 2.16.0 CPU wheel.

| Single-threaded workload | Against unpatched source | Against wheel |
|---|---:|---:|
| Construct a 35.4M parameter model, AVX2 | 2.404–2.451× | 2.592–2.667× |
| Construct four layers in BF16, AVX2 | 3.620–3.689× | 3.679–3.782× |
| Construct twelve encoder layers, AVX2 | 2.479–2.570× | 2.489–2.569× |
| Construct the same 35.4M parameter model, AVX-512 | 3.323–3.486× | 3.593–3.774× |
| Augment batches, AVX2 | 1.271–1.596× | 1.331–1.712× |

The lowest 95% lower bound for the [primary AVX2 workload](../benchmarks/torch-rng-plan.md#version-2)
was 2.395 against the matched build and 2.582 against the wheel. Both exceed
the prespecified 1.5 threshold. The AVX-512 row also changes the vector width.
The batch times moved by more than 25% between runs with either baseline. The
reader also flags that much variation in two million-element fills against
the wheel. Run `python3 -B benchmarks/torch_rng_evidence.py --show` for each
workload, including the small fills used to choose the dispatch limits.

### Version 1

These times are for the earlier implementation with [three known faults](#three-faults-of-version-1), on one thread. The baseline is the unmodified wheel of PyTorch 2.16.0, which runs its AVX2 kernels on every CPU with AVX2. Two sessions on two CPUs of one Zen 5 machine, 12 runs for each workload. The ranges go over the medians of these runs.

| 10^6 numbers | PyTorch, ns a number | AVX2, times as fast | AVX-512, times as fast |
|---|---:|---:|---:|
| `uniform_`, binary32 | 1.50–1.54 | 7.81–8.01 | 14.68–15.49 |
| `uniform_`, BF16 | 2.26–2.31 | 3.13–3.21 | 3.80–3.90 |
| `uniform_`, binary64 | 2.31–2.36 | 4.67–4.93 | 8.24–8.73 |
| `normal_`, binary32 | 1.86–1.89 | 3.11–3.14 | 6.11–6.21 |
| `normal_`, BF16 | 2.66–2.71 | 4.03–4.06 | 8.07–8.27 |
| `normal_`, binary64 | 10.61–10.80 | 1.13–1.13 | 1.16–1.17 |
| `random_(0, 1000)`, int64 | 1.62–1.80 | 4.29–4.79 | 8.29–9.42 |
| `random_(0, 256)`, uint8 | 1.45–1.48 | 1.94–1.95 | 2.56–2.58 |
| `bernoulli_`, binary32 | 3.32–3.39 | 8.55–8.72 | 14.44–15.32 |

| Numbers in a call | `uniform_` | `normal_` | `random_`, int64 |
|---|---:|---:|---:|
| 1 | 0.98–1.01 | 0.96–1.00 | 0.98–1.00 |
| 8 | 0.99–1.01 | 0.98–1.01 | 0.99–1.01 |
| 16 | 0.99–1.02 | 0.96–1.00 | 0.97–0.99 |
| 100 | 1.17–1.21 | 1.17–1.20 | 1.16–1.19 |
| 624 | 2.07–2.11 | 1.89–1.92 | 1.92–1.96 |
| 1,000 | 2.55–2.61 | 2.10–2.13 | 2.25–2.29 |
| 10,000 | 6.06–6.20 | 2.95–2.97 | 3.92–3.94 |

The second table is for AVX2. With AVX-512 the same calls gain 9.60–9.90, 5.38–5.45 and 6.86–7.17 times at 10,000 numbers and nothing up to 16. On a CPU with only SSE2, 10^6 numbers gain 2.43–2.44 (`uniform_`), 1.15–1.16 (`normal_`) and
1.80–1.86 times (`random_`).

- **A loop that is not steady.** The loop of an augmentation (`avx2-batches`) gains 1.33–1.74 times. Its times differ by more than 1.25 times between the runs, in both arms. So do those of the control without random numbers, whose ratio is 0.999 to 1.002.
- **The builds differ.** The new kernels were compiled with Nix's GCC 14, which here adds checks of the stack, frame pointers and cleared registers to many functions. A release build would not. The wheel's kernels were taken as they are, from GCC 13.3. The module of version 1 also took `log` in its version of glibc 2.29, and the wheel takes the older one, which goes through a wrapper. A later [screen](../benchmarks/evidence/torch-rng2-limits.json), which is no evidence, found hardly any difference between the two. Version 2 takes the wheel's `log`, is compiled without these options, and [`plain.py`](../benchmarks/pytorch/plain.py) compares the finished modules with the wheel's kernels.
- **The path to the wheel is part of a module.** Eight strings in each of version 2's modules, five file names and three messages of PyTorch's assertions, name the wheel's
  headers. The build script shortens their paths, but not if the wheel is reached through a symbolic link, as for our modules. So the documented command
  gives other hashes, with equal code in every function. With the wheel behind the same link it gives our modules byte for byte.
- **Repeated parts.** The driver rejected 25 parts because other work ran on the machine, before anyone looked at a time. They were repeated.

`python3 -B benchmarks/torch_rng_evidence.py --show` prints every workload from the [CPU 11](../benchmarks/evidence/torch-rng-11.tar.gz) and [CPU 14](../benchmarks/evidence/torch-rng-14.tar.gz) archives.

## Limits

- One machine. Nothing was timed on Intel, Arm or Apple CPUs, and PyTorch itself was not rebuilt.
- Fills run on one thread, so a large fill on a machine with many cores leaves the others idle, as today.
- The floating-point exception flags after a call can differ from the wheel's. For example, `normal_` with a mean that is NaN also raises the flag for an invalid operation. PyTorch promises nothing about these flags
  and is itself compiled with `-fno-trapping-math`. The numbers do not depend on them.
  But a program that reads the flags can notice: under `numpy.errstate(all='raise')` a function of `numpy.vectorize` that calls `normal_` with a NaN mean raises an
  error with the patch and none without.
- `normal_` in binary64 gains little. It still calls scalar `log`, `sin`
  and `cos`. The difference in the imported version of `log` described
  [above](#version-1) applied to version 1. Version 2 checks common
  imported symbol versions against the wheel with [`plain.py`](../benchmarks/pytorch/plain.py).
- `normal_` with fewer than 16 numbers or with a stride, `random_` over all 64-bit integers, `exponential_`, `randperm`, dropout with a tensor of
  probabilities and the other distributions are unchanged.
- The patch is for PyTorch 2.16.0. It also applies to the main branch at `a30a7ef5`, where it was not built.

## Prior work

The method is known. SFMT and dSFMT are twisters made for vectors, with other streams. VMT19937
([arXiv 2309.16682](https://arxiv.org/abs/2309.16682)) includes a vector form of the original with equal numbers. Haramoto,
Matsumoto, Nishimura, Panneton and L'Ecuyer describe the jump of version 1 (2008).

In PyTorch, issues [22414](https://github.com/pytorch/pytorch/issues/22414) and
[125223](https://github.com/pytorch/pytorch/issues/125223) ask for faster random numbers and were open on 2026-12-22.
[Pull request 207122](https://github.com/pytorch/pytorch/pull/207122) uses MKL for `bernoulli_` and `exponential_` and
changes the numbers. [207630](https://github.com/pytorch/pytorch/pull/207630) covers the transform of `normal_` on Arm.
No change that speeds up the draws and keeps the stream was found in PyTorch's issues, pull requests and
commits.

NumPy's `RandomState`, CPython's `random` and R's `runif` use the same generator one number at a time.
The same blocks would fit `RandomState` best. Nothing was built for them.

## Path to PyTorch

1. The patch adds one header of 369 lines and changes three files.
2. Threads could come later, but need an answer to the hang after `fork()`.
3. PyTorch must decide whether to register AVX-512 kernels that equal AVX2.

Contacting PyTorch needs the maintainer's approval. Nothing has been sent.
