# PyTorch's random fills on the CPU, in blocks

[Header](../benchmarks/pytorch/BlockRandom.h) ·
[Patch](../benchmarks/pytorch/block_random.patch) ·
[Proof](../AsIf/Optimizations/Twist.lean) ·
[Tests](../tests/kernels/torch_rng.py) ·
[Plan](../benchmarks/torch-rng-plan.md) ·
[Evidence](../benchmarks/torch_rng_evidence.py)

```python
model = LlamaForCausalLM(config)   # most of this time is random numbers
```

On the CPU, PyTorch draws every random number from one serial Mersenne Twister. `uniform_`, `normal_`,
`random_` and `bernoulli_` call it once per element, through a function in another file. That
call costs more than all the arithmetic after it, and it keeps the loop scalar.

The stream does not have to change for that to end. The generator makes its state in blocks of 624 words
anyway. The patch takes whole blocks:

```c
refresh(state);                               // 624 words, in vectors
for (i = 0; i < 624; ++i)
  out[i] = scale(convert(temper(state[i])));  // plain loops, in vectors
```

Every number and the generator state after the call **stay the same** in all our tests, for each type, size and stride, and for
any order of calls, on one thread. There is no flag, and a seed gives the results that it gave before.

**Do not use the patch in this form.** An independent audit ran it after the sessions and found [three faults](#three-faults), one of them a
program that hangs. None of them touches the times below, which are for one thread and usual ranges.

Results that are NaN keep their bits too, and so do states that `set_state` restored. One case has no defined result:
PyTorch accepts a state whose counters point past the end of its 624 words, and then reads past them. That is
from its source, and we did not run it.

**Result.** On one thread `LlamaForCausalLM(config)` with 35.4 million parameters takes 77–81 ms instead of 210–219: **2.63–2.80 times as fast** with AVX2, and 3.53–3.68 with the new AVX-512 kernels.
Four layers in BF16 gain 3.13–3.20 times, twelve encoder layers of `torch.nn` 2.48–2.61, and the loop of [issue 22414](https://github.com/pytorch/pytorch/issues/22414) 1.93–1.96. In none of the 840 runs is the speed below 0.95 times
PyTorch's, the limit of the plan. Calls for 1 to 16 numbers gain nothing, and some kinds are up to 4% slower: `normal_` of 16 numbers is slower in every run.

## What the patch does

- **Refresh.** The first loop reads words ahead of the one it writes, at any vector width. The second
  reads 227 words behind, so up to 227 lanes are safe and 228 are not.
- **Conversion.** The expressions are those of PyTorch's `TransformationHelper.h`. Ranges below 2^28 take the
  remainder by a multiplication, as Granlund and Montgomery describe. `bernoulli_` compares integers
  instead of doubles.
- **`normal_`** fills 2,048 uniforms at a time and transforms them while they are in the first cache. The
  transform is PyTorch's own. For AVX-512 the patch adds the same operations on 16 lanes.
- **Threads.** Each thread takes the generator to its own place in the one stream. A jump ahead by
  `J` words multiplies by `t^J` modulo the characteristic polynomial. Its 135 terms come from a formula,
  so there is no table. The patch counts a jump as 12,000 refreshes (`ATEN_RANDOM_JUMP`) and refreshes on shorter
  ways.
- **Small fills.** Rows below 16 numbers and rows with a stride keep the scalar code.
- **Arguments that are not finite.** `normal_` then takes PyTorch's own path. With a finite mean and standard deviation no
  result is NaN: `1 - u` lies between 2^-24 and 1 (2^-53 in binary64), so its logarithm is finite and not positive, and a product
  that overflows stays infinite when a finite mean is added. In binary32 the tests confirm it for most of the 2^24 values of `u`.

PyTorch registers no AVX-512 kernels for these functions, so a CPU with AVX-512 runs the AVX2 ones. The
new AVX-512 kernels return the AVX2 results. They need a registration that PyTorch does not have today.

## Correctness

The [Lean proof](../AsIf/Optimizations/Twist.lean) covers three steps. A vector step of the refresh equals its serial
steps, at any width in the first loop and up to 227 in the second (`twist_low`, `twist_high`), and 228 fails
(`sharp`). The multiplication gives the remainder for all 32-bit words and all divisors (`mod_correct`), and its
multiplier fits into 32 bits (`magic_fits`). If a polynomial maps the top bit of the first word and all later words to zero, then
`t^J` modulo that polynomial jumps `J` words: all later words come out whole, and the first one in its top bit (`jump_state`). The C++ lets
one more refresh follow each jump, which sets the other 31 bits of that word.

Not proved: that the characteristic polynomial does this for the Mersenne Twister, the C++, and the
conversions to floating point. All of this is tested against the wheel's own kernels, in one process:

| Check, for SSE2, AVX2 and AVX-512 | Covers | Does not cover |
|---|---|---|
| `torch_rng.py calls` | 3,000 drawn sequences of calls: ten types, sizes up to 10^7, offsets, strides, transposes, ranges with subnormals and clamps. Then 1,500 generator states whose next numbers lie at a limit | It is a sample |
| `inputs` | All 2^24 values of a 24-bit draw for `uniform_` in four ranges, and most of them for `normal_`, each in binary32, BF16 and binary16. No result is NaN | `normal_` takes two draws. Not every value comes as the first or as the second one, because the two halves of the test overlap, and not all pairs are run. Doubles are sampled |
| `calls`, last steps | `normal_` with 12 pairs of NaN, infinite and huge arguments, in four types. Then 2,000 restored states whose two counters do not fit together | Other pairs. States that point past the end |
| `forced` | The same calls with two threads and a jump on almost every call | The real thresholds. `calls --threads 3 --large 25` runs those, on 10^6 to 10^7 numbers |
| `defects` | 20 planted errors, all caught | Other errors may pass |

These tests need the wheel, so CI does not run them. CI checks the proof and the archived sessions.

**A gap that the defects found.** A limit of `bernoulli_` rounded down instead of up passed every random
call, because only one draw in 2^53 shows it. The crafted states are there for that reason.

**A trap for the patch.** A first form had the vector refresh as a member of the generator's class. The linker
then keeps one copy for all CPU capabilities. The AVX2 kernels ran the SSE2 copy, and only the timing showed it. In
another link order the SSE2 kernels would have run AVX2 code. The header keeps everything in a namespace per
capability.

### Three faults

The audit ran these against the wheel. Its logs are not archived here.

1. **A child process can hang.** If a program has used PyTorch's threads and then calls `fork()`, a child that fills a large tensor with
   random numbers waits forever. With the wheel it returns, because the fill is serial. The wheel's parallel operations, such as an
   addition of large tensors, hang in such a child too. The patch makes the fills one of them. A child that first calls `torch.set_num_threads(1)` returns.
2. **Other numbers with threads and flushed subnormals.** `torch.set_flush_denormal` belongs to one thread. If it differs between the
   threads, a range with subnormal numbers, such as `uniform_(0, 1e-309)`, gives other numbers than the serial fill.
3. **A lost error.** `uniform_` raises an error if `to - from` does not fit into the type. For ranges just above that limit the patch
   returns numbers and moves the generator.

The next version fills on one thread, which removes the first two, and keeps the check. It is not built yet and gets tests for all three and sessions of its own.

**Fused products.** The wheel's AVX2 kernels fuse `x * (to - from) + from` and its SSE2 kernels do not, so the two
already differ in the last bits. Each patched kernel follows the wheel's kernel of the same capability.
That depends on the compiler. The tests used GCC 14 against a wheel from GCC 13.3.

## Speed

The baseline is the unmodified wheel of PyTorch 2.16.0, which runs its AVX2 kernels on every CPU with AVX2. Two sessions on two CPUs of one Zen 5 machine, one thread, 12 runs for each workload. The ranges go over the medians of these runs.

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
- **The builds differ.** The new kernels were compiled with Nix's GCC 14, which here adds checks of the stack, frame pointers and cleared registers to many functions. A release build would not. The wheel's kernels were taken as they are, from GCC 13.3. We did not time a build of ours without these options.
- **Repeated parts.** The driver rejected 25 parts because other work ran on the machine, before anyone looked at a time. They were repeated.

`python3 -B benchmarks/torch_rng_evidence.py --show` prints every workload from the [CPU 11](../benchmarks/evidence/torch-rng-11.tar.gz) and [CPU 14](../benchmarks/evidence/torch-rng-14.tar.gz) archives.

**Threads** were not measured in a session, so this page gives no numbers for them. A fill that was serial can now wait for
a late thread, as other parallel operations of PyTorch can. In a screen with 12 to 16 threads the median call was many times faster, but
one call in ten or more took several times as long as the serial fill of today. PyTorch's own `add_` had the same delays there.

## Limits

- One machine. Nothing was timed on Intel, Arm or Apple CPUs, and PyTorch itself was not rebuilt.
- PyTorch has a second limit for ranges, 2^32 in place of 2^28, in builds with the macro `FBCODE_CAFFE2`. The patch knows only the limit of the public wheels.
- `normal_` in binary64 gains little. Most of its time is in scalar `log`, `sin` and `cos`. The timed module was linked here and takes `log` in its version of
  glibc 2.29, the wheel takes the older one, which goes through a wrapper. A later screen, which is not archived, found hardly any difference between the two. The functions for binary32 have equal versions in both.
- `normal_` with fewer than 16 numbers or with a stride, `random_` over all 64-bit integers, `exponential_`, `randperm`, dropout with a tensor of
  probabilities and the other distributions are unchanged.
- The patch is for PyTorch 2.16.0. It also applies to the main branch at `a30a7ef5`, where it was not built.

## Prior work

The method is known. SFMT and dSFMT are twisters made for vectors, with other streams. VMT19937
([arXiv 2309.16682](https://arxiv.org/abs/2309.16682)) includes a vector form of the original with equal numbers. Haramoto,
Matsumoto, Nishimura, Panneton and L'Ecuyer describe the jump (2008).

In PyTorch, issues [22414](https://github.com/pytorch/pytorch/issues/22414) and
[125223](https://github.com/pytorch/pytorch/issues/125223) ask for faster random numbers and were open on 2026-12-22.
[Pull request 207122](https://github.com/pytorch/pytorch/pull/207122) uses MKL for `bernoulli_` and `exponential_` and
changes the numbers. [207630](https://github.com/pytorch/pytorch/pull/207630) covers the transform of `normal_` on Arm.
No change that speeds up the draws and keeps the stream was found in PyTorch's issues, pull requests and
commits.

NumPy's `RandomState`, CPython's `random` and R's `runif` use the same generator one number at a time.
The same blocks would fit `RandomState` best. Nothing was built for them.

## Path to PyTorch

1. The patch adds one header of about 540 lines and changes three files. A smaller first step is one thread without
   the jump, about 170 lines less.
2. The version to propose is that first step, with the check of the range. Threads would need an answer to the hang after `fork()`.
3. PyTorch must decide whether to register AVX-512 kernels that equal AVX2.

Contacting PyTorch needs the maintainer's approval. Nothing has been sent.
