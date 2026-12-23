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

Every number and the generator state after the call **stay the same**, for each type, size and stride, and for any
order of calls. There is no flag, and a seed gives the results that it gave before.

Results that are NaN keep their bits too, and so do states that `set_state` restored. One case has no defined result:
PyTorch accepts a state whose counters point past the end of its 624 words, and then reads past them. That is
from its source, and we did not run it.

**Result.** SESSIONS: primary, AVX-512, bf16, encoder, issue 22414, losses.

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
  that overflows stays infinite when a finite mean is added. In binary32 the tests confirm it for all 2^24 values of `u`.

PyTorch registers no AVX-512 kernels for these functions, so a CPU with AVX-512 runs the AVX2 ones. The
new AVX-512 kernels return the AVX2 results. They need a registration that PyTorch does not have today.

## Correctness

The [Lean proof](../AsIf/Optimizations/Twist.lean) covers three steps. A vector step of the refresh equals its serial
steps, at any width in the first loop and up to 227 in the second (`twist_low`, `twist_high`), and 228 fails
(`sharp`). The multiplication gives the remainder for all 32-bit words and all divisors (`mod_correct`). If a
polynomial maps the sequence to zero, `t^J` modulo that polynomial jumps `J` words (`jump`).

Not proved: that the characteristic polynomial does this for the Mersenne Twister, the C++, and the
conversions to floating point. They are tested against the wheel's own kernels, in one process:

| Check, for SSE2, AVX2 and AVX-512 | Covers | Does not cover |
|---|---|---|
| `torch_rng.py calls` | 3,000 drawn sequences of calls: ten types, sizes up to 10^7, offsets, strides, transposes, ranges with subnormals and clamps. Then 1,500 generator states whose next numbers lie at a limit | It is a sample |
| `inputs` | All 2^24 values of a 24-bit draw for `uniform_` in four ranges and `normal_`, each in binary32, BF16 and binary16. No result is NaN | `normal_` takes two draws, and not all pairs are run. Doubles are sampled |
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

**Fused products.** The wheel's AVX2 kernels fuse `x * (to - from) + from` and its SSE2 kernels do not, so the two
already differ in the last bits. Each patched kernel follows the wheel's kernel of the same capability.
That depends on the compiler. The tests used GCC 14 against a wheel from GCC 13.3.

## Speed

SESSIONS: table and notes.

**Threads** were not measured in a session, so this page gives no numbers for them. A fill that was serial can now wait for
a late thread on a busy host, as other parallel operations of PyTorch can.

## Limits

- One machine. Nothing was timed on Intel, Arm or Apple CPUs, and PyTorch itself was not rebuilt.
- `normal_` in binary64 gains little. Most of its time is in scalar `log`, `sin` and `cos`.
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
2. PyTorch must decide whether to register AVX-512 kernels that equal AVX2, and whether a fill that was
   serial may use threads.

Contacting PyTorch needs the maintainer's approval. Nothing has been sent.
