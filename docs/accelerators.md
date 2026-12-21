# Accelerator evidence and replay limits

Read the [inference](inference-audit.md), [training](training-audit.md)
and [math](math-audit.md) audits before using the archived results.
The inherited [report at revision `75a79f76`](running.md#accelerator-records)
is the record of the original tables and timings. This page separates
observations about those records from fresh executions.

## What is in the local archive

**Partially supported** for CLM-010 and CLM-016 through CLM-023.
The following file names omit the prefix `.local/evidence/` and suffix
`_evidence.json`. These private files are absent from a clean checkout.
The hashes bind this inspection to particular reports, without authenticating
the original device, executable, exact source revision or compiler flags.

| Report | SHA-256 |
|---|---|
| `nvidia_l4` | `2b4c5c37c38e854c70368c93adbbb3b82da2aae0d36fdeb3fef6ca3638fb3aee` |
| `nvidia_t4` | `a14e59d3c7c240b45132d700085b981c25093cbef91de9f56e3011601ccd98cd` |
| `google_tpu_v5e` | `79199ecab9d8946825f4bd73b76af486e0a4f7e7b37ea41a0b0c0d2a63bedd3e` |
| `google_tpu_v5e_smol` | `85fa90429257b83f8a6d883e144b12a145b091088b72ed9fd53d2dca639fb996` |

The two NVIDIA reports have 18 entries under `hashes` including two
difference counts. The first TPU report has 13. All 13 common entries
match the repaired JAX CPU probe, including a single token ID.
No word-by-word comparison across those three devices is available here.
The TPU model file contains the same **four** old digests as the native
control. Its reported 797,952 floats omit earlier logit vectors and include
padding. In particular, this report cannot be used to validate the new
driver's entire trace. See the separate [physical T4 pilot](#physical-t4-pilot)
and the current JAX checks for new evidence.

### Scope of the archived arithmetic checks

**Overstated** for the L4 exhaustive cube-root comparison. At `75a79f76`,
`k_check_cbrt_range` skips both signs of every NaN word. `main` sets
`cbrt_tested = 4294967296ULL` unconditionally in all-input mode.
That leaves at most **4,278,190,082** comparisons, assuming successful
coverage of all launches. It compares against `(float)cbrt((double)x)`
on the same device without establishing the reference rounding. The
NVIDIA library mismatch count 517,699,732 does not measure ULP distances.
Reproduce the accounting error without any hardware by inspecting the
two branches in the inherited [CUDA driver](../kernels/cuda/asif_h100.cu)
and subtracting `2 × (2^23 − 1)` from `2^32`.

The L4 reciprocal-square-root sweep checks only NaN class for NaN
answers. For finite positive inputs its checker uses a binary64 candidate
and signed FMA residuals at the candidate and one adjacent midpoint.
The square of a 25-bit midpoint fits exactly in binary64. The method
also relies on having a sufficiently close candidate, correctly rounded
residual sign, and the intended device lowering. No per-chunk coverage
record or original binary accompanies these totals. The T4 counts are
smaller by design (4,194,304 cube-root and 17,956,864 reciprocal-root
inputs). The reported zero mismatch counts cannot establish the broader
five- or seven-device assertion in the old matrix.

The v5e record identifies a TPU backend, enables the driver's binary64
probe, and reports zero discrepancies for three routines on **65,536
adjacent positive words beginning at 1**. The references are NumPy
binary64 expressions cast to binary32. Native alternatives have
28,779 discrepancies each for rsqrt and 1/sqrt, 15,372 for reciprocal,
8,778 for sqrt. Identical counts by themselves cannot identify a compiler
rewrite. Neither an all-words claim nor a pure-binary32 claim follows.

### Shape and speed

The archived first-row differences for 576-column matmul at batch 1
versus 64 are 482 (L4) and 509 (T4) with TF32 disabled. The v5e report
has 576 (default) and 481 (highest precision). The old PyTorch notebook
did not seed its inputs. The JAX suite uses its own generator. Neither
the arrays nor the selected arithmetic schedules are established as
identical across implementations. See the [CPU controls](inference-audit.md).

**Unresolved** for published-style speed ratios in the old report.
The v5e file has a roughly sixfold *slowdown* for the tiled softmax
against `jax.nn.softmax`, with 1,999 different words out of 2,048.
The inherited CUDA notebook called a separate PyTorch stopwatch a paired
comparison. No paired samples, shared input arrays, uncertainty or common
accuracy criterion were retained. The old attribution of a 20–70×
difference to compiler controls compares implementations with different
algorithms and intermediate arrays. A slowdown with barriers can be real
without establishing that causal claim. The [scientific comparison](training-audit.md)
separates the actual operations, including the dense attention storage.

## Local checks

- `make cuda-ptx-check` compiles a C probe to LLVM IR and lowers it to
  sm_90 PTX with LLVM 23. It looks for selected instruction spellings.
  This is a cross-compilation check. It never compiles the complete
  notebook with nvcc or observes SASS executed on a device.
- `make tpu-dryrun` runs host examples and a parser check. It does not
  call JAX on a TPU. The [CPU XLA test](running.md#inference-words)
  compiles and executes the actual inference code.
- `make colab-check` previously parsed JSON and compiled two Python
  sources. A stale notebook could pass. It now regenerates the two
  documents offline and checks bytes including embedded sources and
  stable cell IDs. This checks template consistency, without claiming
  runtime success or validation against every notebook schema rule.
  The CUDA template requests embedded PTX and SASS and rejects missing
  kernel listings. Both templates require successful child processes.
  No credentials, uploads, paid jobs or cloud setup are needed to run
  these local checks.

## Replacement root checks

[The integer predicates](../kernels/cuda/root_check.h) check the supplied
result, without seeding from a library approximation. The observables
are binary32 round-to-nearest-even output words, signed zeros and
infinities, and quiet NaN class (any sign and payload). Exception flags
and errno are outside the test. Cube root is odd. For reciprocal square
root, negative nonzero arguments including −∞ give quiet NaN, ±0 map
to signed infinities and +∞ maps to +0.

For a positive finite nonzero input x both results are normal. Indeed
`2^-149 ≤ x < 2^128` gives cube roots between `2^-50` and `2^43` and
reciprocal square roots between `2^-64` and `2^75`. Write x as `a·2^b`
with a positive integer below `2^24` (no hidden bit on a subnormal)
and a proposed magnitude y as `d·2^e` with `2^23 ≤ d < 2^24`.
The upper midpoint is `(2d+1)·2^(e−1)`. The lower uses `2d−1` at the
same scale except at a power of two above the smallest normal, where
it is `(4d−1)·2^(e−2)`. The latter accounts for the halved spacing.
The predicate rejects nonnormal candidates before this step.

For each midpoint `m·2^k` compare the following integers with powers of two.

| Operation | Left | Right |
|---|---|---|
| cube root | `m²·m` | `a·2^(b−3k)` |
| reciprocal square root | `m²·a` | `2^(−b−2k)` |

Monotonicity on positive arguments gives the rounding cell. The lower
comparison must be ≤ and the upper ≥, excluding equality for an odd y.
The largest product is below `2^75`. Split the square into two 32-bit
limbs. The product of the lower limb and a factor below `2^25` fits
in 57 bits. The upper limb times the factor plus carry fits in 44.
A negative shift puts the right side strictly below the left, and
shifts ≥75 put it above. This also avoids undefined shifts by 64.

**Reproduced under stated assumptions** on z with Clang 23.1.5, native
`-O3 -ffp-contract=off -fno-fast-math -fno-lto`. On 1,122,816 input rows
per operation (overlap possible), the [host test](../tests/cross/roots.c)
checked the CUDA header's C path and the predicates against MPFR 4.2.2
at precision 24, with the explicit −0 convention. Finite nonzero roots
need no extra rounding to fit the binary32 exponent range. It rejected
both neighboring words of each finite nonzero MPFR answer and checked
sign and NaN mutations. LLVM lowered both predicates to PTX. Neither
test exercises the complete CUDA driver.

The new device code counts evaluations per chunk, compares each count
with its launch interval, checks contiguous full-mode coverage, records
the lowest failing input in each bad chunk and no longer skips NaNs.
The changed comparison contract has JSON tag `integer-midpoints-v1`.
Do not transfer the archived totals to this checker.

## Physical T4 pilot

**Reproduced under stated assumptions.** On 2026-12-21 UTC a private
Colab CLI 0.8.1 session ran [the pilot](../tests/cross/cuda_pilot.py)
at `68bde2d520168085105a8617d11168c7963b2abb`. The
[stdout record](../tests/colab/evidence/t4-pilot.txt) includes file
hashes, launch ranges, the result summary and selected PTX and SASS.
The Tesla T4 reported 40 SMs, compute capability 7.5, 15,360 MiB,
driver 580.82.07 and CUDA driver API and runtime 13000. Compilation
used nvcc V13.0.88 with GCC 13.3.0 and the recorded sm_75 options.

For each root, each of 16 launches uses 4096 blocks of 256 threads.
The raw word comprises a 4-bit chunk, an 8-bit iteration, a 12-bit
block and an 8-bit thread. This gives a bijection on the source index
space. The per-chunk counters each reported 2²⁸. The project cube
root and reciprocal square root passed the integer predicates at every
input. The CUDA `cbrtf` and `rsqrtf` alternatives failed on 517,699,732
and 463,314,104 words respectively. The explicitly staged reciprocal
square root failed on 556,013,448 words. Its count in every range
agrees with the [host integer reconstruction](rsqrt-cr.md), including
the subnormal range. The leading interpretation is a numerical
difference under the chosen specification. The alternatives are not
required here to promise correctly rounded results.

The actual SmolLM2 RMSNorm kernel matched an integer oracle for every
word on the three 4,096-row sparse grids and five additional width-64
rows. One of these has two nonzero inputs in the same lane in distinct
blocks. It catches a reset of the accumulator at the block boundary.
Enabling FTZ changed both signs of the tiny-input examples to signed
zero. PTX requests rounded operations. SASS includes reciprocal and
reciprocal-root instructions, FMA refinements and individual FTZ
instructions even in the precise build. An isolated opcode does not
specify the behavior of the entire sequence.

The evidence depends on the runner, launch semantics, compiled
predicate and transfer of counters. The disassembly is partial and
does not attest instruction execution. Other suite entries are
fixed workload checks with hashes or selected outputs. Timing lines
in the log are incidental. The initial two attempts failed before
script execution on a closed WebSocket. A third run returned success
without child output. It was excluded. The retained run explicitly
relayed stdout. A subsequent runner change requires fresh JSON and
independently checks the staged total. The offline validator checks
the original record and deliberately rejects corrupt intervals,
truncated output, inconsistent aggregates and altered RMSNorm data.

## Physical v5e pilot

**Reproduced under stated assumptions** for selected controls from
CLM-010 and CLM-016. The private 2026-12-21 [TPU record](../tests/colab/evidence/v5e-pilot.txt)
confirms one TPU v5 lite, TFRT, 16,909,336,064 bytes reported as the
memory limit, JAX and jaxlib 0.11.2 and libtpu 0.0.50. The device
interface did not expose a separate firmware version. A startup
warning about transparent huge pages was removed from the retained
output. No runtime settings were changed in response.
The [local control](../tests/colab/evidence/cpu-pilot.txt) uses
JAX and jaxlib 0.12.1 on the Zen 5, restricted to CPUs 14 and 15.
Both runs used the [same source](../tests/cross/jax_pilot.py) at
`539c0a81`. They report matching input hashes. Backend and JAX
version both vary, so comparisons do not isolate the hardware.

Each native root expression was separately compiled on 65,536 binary32
inputs, words `3f800000` through `3f80ffff`. The host references use
[integer comparisons](../tests/cross/binary32.py) to round both direct
and staged expressions. JAX x64 was disabled for these tests.

| Differences | CPU | TPU v5e |
|---|---:|---:|
| Native sqrt against RN sqrt | 0 | 8,778 |
| Native reciprocal against RN reciprocal | 0 | 15,372 |
| Native rsqrt against direct RN | 16,724 | 28,779 |
| `1/sqrt` against native rsqrt | 0 | 0 |
| `1/sqrt` against staged RN | 30,654 | 39,273 |
| `1/barrier(sqrt)` against staged RN | 0 | 14,497 |
| Integer rsqrt against direct RN | 0 | 0 |

Optimized HLO shows the rewrite to `rsqrt` for `1/sqrt` on **both**
backends. With the optimization barrier it shows separate sqrt and
divide. Preserving these operations does not guarantee correctly
rounded primitives. For instance, on the TPU input `3f8003bd` the
staged reference is `3f7ffc44` and the barrier result `3f7ffc42`.
The record contains HLO excerpts, not a TPU instruction listing.

On the same 57,816 raw triples, JIT integer FMA, separate multiply
and add, division and reciprocal root passed the host integer oracle
on both backends. NaNs compare by class. With floating arithmetic the
barrier expression still differed from the separate reference 737 times
on CPU and 713 on TPU. The independent 1,024-row Q4 projection checks
actual packed input arrays and all score words. This fixture enables
JAX x64 and highest matmul precision. On CPU the plain expression
matches the fused reference and differs from the separate one in
794 rows. On TPU all variants match the separate result. There is no
basis to transfer the CPU contraction to every TPU projection.

For the same seeded 576-column inputs, batch 1 versus 41 and batch
1 versus 64 each changed 479 of the first row's 576 words on CPU
at both default and highest matmul precision. On TPU the counts
were 576 and 484 respectively. A **different**, integer control
rounds scaled inputs to int8 and requests int32 outputs. All rows
at the three sizes matched the host int64 product. The absolute dot
sum is bounded by `576 × 127²`. This does not establish fidelity
to the floating-point matmul or general batch invariance.
