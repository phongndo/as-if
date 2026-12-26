# Accelerator evidence and replay limits

This page covers the [Tesla T4](#physical-t4-pilot) and
[TPU v5e](#physical-v5e-pilot) pilots and older private reports.
They provide limited execution evidence. For other device runs see
the [inference](inference-audit.md), [training](training-audit.md) and
[math](math-audit.md) audits. For archived GPU performance studies see
[XLA](xla-sorts.md) and [cuDF](cudf-sorts.md). Their builds, workloads
and baselines are specific to those studies.

The [raw NaN experiment](nan-messages.md#tesla-t4-and-its-x86-host)
has a separate [T4 record](../tests/oracle/evidence/nan-words-t4.txt)
and [offline reader](../tests/oracle/cuda_words.py). It compares host
and device return words, including payload and sign. Its full input
coverage applies only to `logf` and `sinf`. See the [run guide](running.md#independent-math-reference)
for the distinction between direct comparisons and normalized digests.

## What is in the local archive

Four older reports are kept in the ignored `.local/evidence/` directory and are
absent from a clean checkout. Their hashes identify the files. They do not
authenticate the device, the program or its flags.

| Report | SHA-256 |
|---|---|
| `nvidia_l4_evidence.json` | `2b4c5c37c38e854c70368c93adbbb3b82da2aae0d36fdeb3fef6ca3638fb3aee` |
| `nvidia_t4_evidence.json` | `a14e59d3c7c240b45132d700085b981c25093cbef91de9f56e3011601ccd98cd` |
| `google_tpu_v5e_evidence.json` | `79199ecab9d8946825f4bd73b76af486e0a4f7e7b37ea41a0b0c0d2a63bedd3e` |
| `google_tpu_v5e_smol_evidence.json` | `85fa90429257b83f8a6d883e144b12a145b091088b72ed9fd53d2dca639fb996` |

The reports support less than they appear to:

- **L4 cube root.** The checker skipped every NaN word but recorded 2³² tested
  inputs. At most 4,278,190,082 were compared. The reference was the device's
  own binary64 cube root narrowed to binary32, whose rounding was not
  established.
- **L4 reciprocal square root.** The checker depends on a close candidate and
  a correctly rounded residual on the same device. No per-chunk coverage was
  recorded.
- **T4.** The counts are smaller by design: 4,194,304 cube-root and 17,956,864
  reciprocal-root inputs. The tracked run below replaces them.
- **TPU v5e arithmetic.** Three routines had no differences on 65,536 adjacent
  positive words starting at 1. The references were NumPy binary64
  expressions narrowed to binary32. This is not an all-input result.
- **TPU v5e model.** The file holds four digests. Its count of 797,952 floats
  omits earlier logit vectors and includes padding, so it does not validate a
  whole trace.

The digests shared by the two GPU reports and the first TPU report agree. No
word-by-word comparison between those devices is available.

The first row of a 576-column product changed with batch size in all three
reports. The inputs and schedules were not the same across them, so the
counts cannot be compared. The [CPU controls](inference-audit.md) use shared
inputs.

## Local checks

None of these needs a device, an account or network access.

- `make cuda-ptx-check` compiles a C probe to sm_90 PTX with LLVM 23 and looks
  for selected instructions. It does not compile the full notebook.
- `make tpu-dryrun` runs host examples and a parser check. It does not call
  JAX on a TPU. The [CPU XLA test](running.md#inference-words) compiles and
  runs the actual inference code.
- `make colab-check` regenerates the two notebooks and compares every byte,
  including the embedded sources. It does not run them.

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

The [host test](../tests/cross/roots.c) checked the C path of the CUDA header
and the predicates against MPFR 4.2.2 on 1,122,816 input rows per operation.
It rejected both neighbors of each finite nonzero answer, and sign and NaN
mutations. It does not exercise the complete CUDA driver.

The device code counts evaluations in each chunk, checks that the chunks
cover the full range, records the lowest failing input and does not skip
NaNs. The totals in the older reports came from another checker.

## Physical T4 pilot

[The pilot](../tests/cross/cuda_pilot.py) ran on 2026-12-21 at revision
`68bde2d5`. The [output record](../tests/colab/evidence/t4-pilot.txt) includes
file hashes, launch ranges, the result summary and selected PTX and SASS.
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
fixed workload checks with hashes or selected outputs. Timing lines in the
log have no protocol behind them and support no claim. Three earlier attempts
produced no output and were excluded. The offline validator rejects corrupt
intervals, truncated output, inconsistent totals and altered RMSNorm data.

## Physical v5e pilot

The 2026-12-21 [TPU record](../tests/colab/evidence/v5e-pilot.txt)
reports one TPU v5 lite, TFRT, 16,909,336,064 bytes reported as the
memory limit, JAX and jaxlib 0.11.2 and libtpu 0.0.50. A startup warning about
huge pages was removed from the retained output.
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

Optimized HLO shows the rewrite to `rsqrt` for `1/sqrt` on both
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
were 576 and 484 respectively. A different, integer control
rounds scaled inputs to int8 and requests int32 outputs. All rows
at the three sizes matched the host int64 product. The absolute dot
sum is bounded by `576 × 127²`. This does not establish fidelity
to the floating-point matmul or general batch invariance.
