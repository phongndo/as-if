# What an inference match checks

This page audits [quantized dots](quantdot.md), [model traces](smol-4silicon.md),
[RMSNorm](rmsnorm.md) and [paging](paged-attention.md). It also covers
the [single-key intervention](#an-invisible-rotary-key-can-change-a-later-decision).
The [gradient and optimizer tests](frontiers.md) have separate native
controls. [Replay](running.md#inference-words).
Inherited revision `75a79f767b7779d53a85dfc01bfbd352a951f669`. On a Ryzen
9 9950X (Linux x86-64), JAX and jaxlib 0.12.1, CPU, x64 enabled, highest
matmul precision, `--xla_cpu_enable_fast_math=false`, two CPUs 14,15. These
are correctness tests. None of the incidental timings are used.

## A quantized projection can acquire a floating-point contraction

Refuted for the inherited JAX expression on this CPU configuration.
For a row of 128 blocks of 32 inputs, let `d` be the signed integer dot of
Q4 nibbles biased by 8 and Q8 bytes. The low nibbles correspond to the
first 16 activations. Even the bound `32 × 8 × 128` fits both int32 and
the binary32 significand. The contract for each block, starting from +0,
is binary32 nearest even at each R.

```text
s = R(weight_scale * activation_scale)
a = R(a + R(s * d))
```

[The oracle](../tests/cross/q4_jax.py) separately regenerates all input
bytes and scale words, including rounding the scale constants from decimal
rationals, using [integer binary32 arithmetic](../tests/cross/binary32.py).
It extracts the suite's JIT expression and inputs, then compares every
output word to both this recurrence and `R(a + s*d)`. The four inherited
arrays in argument order have concatenated SHA-256
`d26e9aa819b02880ffb3ac60c6ba98dd9773d1a3f84d8fc1b27532a6f12990fc`.

First divergence at row 0, zero-based block 2. The accumulator is
`3e8679aa`, `s=3a66310d`, `d=4710`. Separate roundings give `408cc0ef`,
a single rounding gives `408cc0ee`. After all blocks, 794 of 1,024 words
differ between the two references.

| Expression before adding to a | Differences from separate | Differences from fused | Word hash |
|---|---:|---:|---|
| Inherited `lax.mul` | 794 | 0 | `b40ef28f070a6264` |
| binary64 product converted back to binary32 | 794 | 0 | `b40ef28f070a6264` |
| Barrier around binary32 product | 0 | 794 | `88f781674f057025` |

The emitted CPU objects for the first two forms contained `vfmadd213ps`.
The third had separate `vmulps` and `vaddps`. Promotion alone failed even
though a product of two finite binary32 numbers is exactly representable
in binary64. JAX documents
[optimization_barrier](https://docs.jax.dev/en/latest/_autosummary/jax.lax.optimization_barrier.html)
as preventing fusion across it. A barrier does not implement gradual
underflow or turn a binary64 multiply-add into a binary32 FMA.

On this input the v6e driver normally exits at the projection check.
`python -O` disables its numerical assertions. That invocation exited
successfully with eight different entries among the 13 recorded hashes
relative to the barrier version (Q4, transformer hidden/logits/all-B,
autoregressive K/V/hidden, AdamW). The token checks still matched. This
also prevents using the exit status alone to authenticate old reports.
The TPU-named labels on CPU runs describe no hardware measurement on a TPU.

## Same prompt and tokens, different logits and persistent state

Reproduced under stated assumptions for B=1 vs B=41 on the pinned
41-token prompt within the inherited JAX CPU configuration. Refuted
for equality to the native CPU path in the same experiment. This is
independent evidence about portability, without a new physical TPU run.

The [C control](../tests/inference/trace.c) uses the project's own model
and x86-64 normalization routine, Clang 23.1.5, native AVX-512, `-O3
-fno-fast-math -ffp-contract=off -fno-lto`, nearest rounding. It is a
differential reference for this operation order. The C and JAX paths
share the numerical design and input weights. Neither establishes ideal
real-valued inference or equivalence to other SmolLM2 implementations.

The [reader](../tests/inference/replay.py) requires Q4_0 GGUF SHA-256
`dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307`.
Compare little-endian uint32 greedy IDs [24], binary32 logits [24,49152],
K and V [30,3,65,64] in that order. The final generated token is predicted
but never fed back. Each cache has 64 live positions and one zero position
per head (5,760 padding words). The older 797,952-float comparison counts
the last logit vector and both padded caches. Its mismatch counter combines
K and V at equal offsets with OR.

For each JAX prefill schedule, all 24 argmaxes matched native C.
Nevertheless logit word 0 was `c02fa620` vs `c02f6560` in C, K[64] was
`bee9e672` vs `bee9e674` and V[313984] was `3cc5ec00` vs `3c7ef800`
(flat indices). The [instrumented baseline](../tests/inference/inherited.py)
checks the original source digest and records the arrays outside the JIT.

| Products with a barrier | Logit differences / 1,179,648 | K / 374,400 | V / 374,400 |
|---|---:|---:|---:|
| None | 1,179,627 | 90,593 | 21,886 |
| Linear only | 1,179,627 | 90,593 | 21,886 |
| Rotary only | 1,179,627 | 29,819 | 21,886 |
| Linear and rotary | 1,179,627 | 29,819 | 21,886 |
| From linear through end of script | 0 | 8,476 | 0 |
| Every explicit `lax.mul` | 0 | 0 | 0 |

The table compares sequential JAX to sequential C. The baseline and
all-barrier results also held for batched JAX. In the penultimate row
K[394] is `bd756900` vs `bd7568f0` even though every greedy logit agrees.
These source-region interventions can change optimization elsewhere.
They establish sufficiency for this example, without identifying a unique
root cause at every changed word. Q4_0 half scales times a power-of-two
activation scale, in particular, have a different significand distribution
from the synthetic Q4 test.

The 1,928,472-word C stream has SHA-256
`e447b7decba2ff96f8fd85bac0e45c30888e36745fb1ca50cb62159d3a479197`.
Both original JAX streams had
`ae2b3a9c673df7adbb00f821f050308c7b6e37c9583fbb19c2de3920be39dc97`.
Hashes identify runs. The comparisons above used all words, including
signed zeros. They cannot establish equality on other prompts, shapes,
backends or compiler versions.

## Weights

Refuted for unconditional input authentication in the inherited JAX
model driver. On the inherited source, `ensure_gguf("README.md")` returns
`"README.md"`. The old download branch checked the BF16 digest, the
existing-file branch skipped it. This observation concerns the check before
parsing. It does not mean that a non-GGUF file can reach inference.

Reproduced under stated assumptions for the pinned BF16 → Q4_0
conversion and direct Q4_0 decoding. The repaired loader checks the existing
or downloaded bytes first. BF16 SHA-256
`bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca`.
On the 9950X, NumPy 2.5.5, [the offline test](../tests/inference/quantize.py)
repacked every decoded matrix to low/high nibbles and verified each scale
as a lossless binary16 conversion, including the sign of zero. All 272
tensor names and shapes agreed after dropping unit padding dimensions.
Both paths matched the pinned Q4_0 payloads byte by byte, 4,202,496
blocks of 18 bytes and 35,136 binary32 normalization coefficients
(75,785,472 bytes). This excludes header data and alignment. The test uses
the driver's own header parser. It checks equivalence on these weights,
without proving a general quantization algorithm.

## Repaired CPU JAX comparison

The two drivers put an optimization barrier after explicit non-fused
products and use the [integer scale helper](attention-boundary.md#jax-scaling-repair).
The JAX suite now checks its fixed hashes under `python -O` too. Its
quantized projection matched every separately rounded word. All four
combinations of the two pinned weight files and prefill schedules matched
the complete C stream on the 9950X. [The model driver](../kernels/tpu/asif_smol_tpu.py)
checks the whole-trace digest, compares the schedules directly and can
write both traces for the independent C comparison. JSON schema 2
retains the four older hash fields. It counts K and V separately, covers
all logit vectors and omits the single-run timings.

In the same run the first output row of JAX matmul, 576 input and
576 output columns, had 482/576 different words at batch size 1 vs 64
both with default precision and with highest precision. Inputs were
generated by the suite with JAX seeds 99 and 42. The two softmax
algorithms disagreed on 1,950/2,048 words. They have different numerical
contracts. The gradient order check in this driver reduces fixed-point
values on the host before JAX AdamW. No distributed collective was
executed.

The older residual algorithms still rely on representability and the
chosen device's arithmetic. In particular the binary64 fallback for FMA
can double round. A hash match for these workloads does not remove the
[arithmetic limitations](jax-audit.md). Recheck any new compilation.

## Host visibility in the Vulkan tests

Overstated for portable host observations in CLM-009/010 and
CLM-015–019. An independent read of the inherited command buffers
found a missing synchronization step. For example, at `75a79f76`
`tests/kernels/vulkan_llm_smol.c` puts only shader reads and writes
in the destination access mask at line 176. It submits, waits for queue
idle, and reads the mapped logits at lines 479–480 and 494–495.
There is no host-read dependency. The BF16 harness in `vulkan.c` and
its capture path do include one.

The [Vulkan queue wait](https://docs.vulkan.org/refpages/latest/refpages/source/vkQueueWaitIdle.html)
has the effect of waiting on submission fences. The
[fence rules](https://docs.vulkan.org/spec/latest/chapters/synchronization.html#synchronization-fences)
separate execution completion from visibility to host accesses.
Coherent mapping removes a cache maintenance requirement. A shader
write still needs a dependency with the host read, as in the
[Khronos readback example](https://docs.vulkan.org/guide/latest/synchronization_examples.html#cpu-read-back-of-data-written-by-a-compute-shader).
The same omission occurs in the hypot, cbrt, explog, softmax, RMSNorm,
Q4, transformer and autoregressive harnesses. The transfer paths in
hypot and explog need separate consideration.

In the pre-repair control on the 9950X, `make gpu-smol` produced the four
expected digests with Mesa 26.3.1 RADV. The validation layer did not
report the missing dependency. We have a missing API guarantee, no
observed stale word. To inspect the original commands use

```sh
jj file show -r 75a79f76 tests/kernels/vulkan_llm_smol.c |
    grep -nE 'dstAccessMask|vkEndCommandBuffer|vkQueueWaitIdle|b_log.mapped'
```

The nine harnesses now [finish each storage command buffer](../tests/kernels/vulkan_sync.h)
with an explicit dependency from shader or transfer writes to host
readback and later compute or copy operations. `make vulkan-sync`
records the API arguments with stubs, checks both producer kinds and
verifies error propagation. On the 9950X, the nine normal workloads returned
success on RADV with Khronos validation 1.4.363.0 and
`VK_LAYER_VALIDATE_SYNC=1`. The eight smoke targets through autoregressive
decode also passed on llvmpipe. This tests the configured commands, with
no inference about benchmark throughput or formal ISA semantics.

## Physical replay of the fixed prompt

Reproduced under stated assumptions after the scaling and host
visibility repairs. The [Vulkan](../tests/kernels/vulkan_llm_smol.c)
and [Metal](../tests/kernels/metal_llm_smol.m) drivers now copy the
full logit vector after each choice, check completion, and export
[the same words](../tests/inference/words.h) without gaps between cache
layers. They do sequential prefill. Token lookup/dequantization and
greedy argmax run on the host. A match says nothing about an all-GPU
model or GPU batch invariance.

The original comparison reported all 1,928,472 words matching the
x86-64 C stream for each row. The macOS traces were copied back and
compared directly on the 9950X. Neither Apple execution has a tracked
run log.

| Path | Configuration |
|---|---|
| ARM64 C | Apple M5 Pro, Apple Clang 21.0.0, `-O3 -mcpu=native -fno-fast-math -ffp-contract=off -fno-lto`, single thread |
| Metal | Same host, same host FP flags, `MTLMathModeSafe`, shared storage, wait and check after each position |
| Radeon Vulkan | 9950X, RADV RAPHAEL_MENDOCINO, Mesa 26.3.1, Clang 23.1.5 host, coherent buffers |
| Software Vulkan | 9950X, llvmpipe LLVM 21.1.8, 256 bits, two workers |

The [replay](running.md#physical-model-traces) covers a single weight
file, prompt and greedy trajectory. All four paths share some host
code, e.g. embedding and argmax. This is stronger evidence for equality
on these data than final hashes, with common-mode errors still possible.
No claim about performance follows.

The [separate T4 record](../tests/colab/evidence/t4-projection.txt)
retains counts and digests for both prefill schedules. Its serial and
batched SHA-256 values agree with the [CPU trace identity](../tests/inference/replay.py).
The [historical controls](../tests/inference/history.sh) exercise
failures in older comparisons. A passing host control is evidence
about the checker and does not rerun that GPU.

## Batched residual aliasing

Refuted for the inherited C source as a defined implementation of
CLM-019 on the batched path. In `llm_smol.h` at `75a79f76`, lines
784, 801 and 807 pass the same address in positions one and three of
`asif_vec_add_f32(H, O, H, D)`, once per affected row. The helper reads
through `const float *restrict a` and writes the same objects through
a separate `float *restrict out`. That violates [C11 6.7.3.1
paragraph 4](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=142)
for every nonempty call. The sequential path uses different buffers.

On the 9950X, GCC 16.2 diagnoses all three calls with
[`-Wrestrict`](https://gcc.gnu.org/onlinedocs/gcc/Warning-Options.html#index-Wrestrict).
Clang 23.1.5 with inlining disabled emitted `noalias` parameters
together with calls whose first and third SSA arguments were identical.
Observed numerical agreement is compatible with undefined behavior.
There is no demonstration of a wrong output caused by those assumptions.

To reproduce against the original files, use the following in the
pinned development environment.

```sh
mkdir -p build/original-alias
git archive 75a79f76 kernels/x86_64 tests/kernels/llm_smol.c |
    tar xf - -C build/original-alias
src=build/original-alias/tests/kernels/llm_smol.c
gcc -std=c11 -D_POSIX_C_SOURCE=200809L -Werror=restrict -O3 \
    -fno-fast-math -ffp-contract=off -fsyntax-only "$src"
clang -std=c11 -D_POSIX_C_SOURCE=200809L -O2 -ffp-contract=off \
    -fno-fast-math -fno-inline -S -emit-llvm "$src" -o build/original-alias/smol.ll
grep -E '(define|call).*@asif_vec_add_f32' build/original-alias/smol.ll
```

Before the repair the [schedule comparison](../tests/inference/schedules.py)
passed on the 9950X and on Apple M5 Pro. The serial streams were compared
directly across hosts, 15,570,498 words after removing checked zero
padding. The serial executions avoid the alias violation. The batched
runs here document the original symptom-free behavior only.

The repaired batched path updates the row through a single pointer
with a separate, disjoint addend. `make smol-alias` compiles the real
inference consumer with GCC diagnostics promoted to errors.
It passed, as did all 15 [schedule replays](../tests/inference/schedules.jsonl)
on the 9950X (one and two threads) and an Apple host (one and eight), comparing against
the previous serial words. This addresses the three alias violations
above. A warning-free compile does not prove absence of every alias or
lifetime error.

## Prompts, continuations and compiler settings

The [test cases](../tests/inference/schedules.py) include a single
maximum token ID, repeated zeros, alternating minimum and maximum IDs,
repeated token 33, the demonstration prompt, and ten fixed generated
sequences with lengths around 32, 64, 128 and 256. For each case the
serial C control uses the smallest stride that fits the live cache.
We check chunks up to 7 and 16, full prefill, and per-head padding of
0, 1, 3 or 17 positions. Each padded word must be positive zero before
it is removed. A final replay feeds the prompt and all previously
generated tokens except the last as one prefill. Its final scores and
entire cache must match. This tests prefix dependence on these
examples, without quantifying over all lengths or schedules.

Reproduced under stated assumptions for the tested CPU schedules
after the [alias fix](#batched-residual-aliasing). Raw compact outputs
matched between hosts. Manifest SHA-256
`eb05697d7ec141e2a14d71da0978fe891ab4c6c4ded76e6aae04f3d1ee571265`
includes both the serial request and compact result digests. On the 9950X,
three threads also matched with Clang 23.1.5 native with full LTO
(LLD 23.1.5), native without LTO and `-march=x86-64-v3` without LTO,
and GCC 16.2.0 native and `-march=x86-64-v3` without LTO. The v3 builds still link the same
handwritten AVX-512 normalization object. They test alternative C
paths on the same machine. The initial LTO attempt failed because
`ld.lld` was absent from the default shell's PATH. The explicit LLVM
linker path resolved it.

Refuted with contraction enabled. Keeping `-O3 -march=native
-fno-fast-math` and changing only `-ffp-contract=off` to `fast`
changed 733 (Clang) and 1,226 (GCC) K words in the first case even
without batching. First difference K[66], `3d92d544` vs `3d92d548`.
All 98,304 scores, both greedy tokens and all V words still matched.
The programs were compiled separately. These counts are observations
about their generated code, independent of any conclusion about whether
a particular source pragma was honored.

## Minimal Vulkan failure

Refuted for extending the demonstration to arbitrary prompts under
the inherited Vulkan arithmetic. After the scale, alias and visibility
repairs on the 9950X, Mesa 26.3.1 RADV, one token 9384, one prediction and
cache stride 1 suffice. The token choice matches. In the 30-layer state,
5,544/5,760 K and 5,538/5,760 V words differ. K[193] is `40fa4187`
instead of `40fa4091` and V[192] is `bd27f880` instead of `bd26f480`.
There are 49,149 different logits. The RADV stream has SHA-256
`438bd2a37ac1518c10677e8ca845350d2db5094d5cd5531e1d2f1961f54c3bda`.

On the 15-case grid, RADV differed at generated input lengths
31, 32, 33, 63, 64, 127, 128, 129 and 257. The bad cases were the
same with 17 extra cache positions per head. The 32-, 63- and
257-token cases also had three different greedy choices each. First
choices (CPU → RADV) were 198 → 216, 4725 → 371 and 340 → 198.
Subsequent cache comparisons in these three cases include different
tokens fed back. Apple Metal matched the CPU throughout, tight and
padded. llvmpipe matched throughout with tight stride. All checks
compared the arrays directly. We have no statistical estimate of
failure probability on natural prompts.

[Replay the probes](running.md#prompt-and-schedule-comparison).
Changing only the prompt or stride exercises the same shader code.
The former fixed-prompt tests did not expose these failures.

## Three independent RMSNorm failures (CLM-016)

Refuted as a general claim for the original Vulkan shader. No model
or reduction-order disagreement is needed. At width 576 put `i/128` in
column 0, fill all other inputs with positive zero, set every weight to
one and use binary32 `1e-5`. The total is a single rounded square.
[The reference](../tests/cross/rms_rows.py) rounds every step with
integers, including the reciprocal of the width and the square root.
The following hex words were observed on the 9950X, Mesa 26.3.1 RADV,
`RAPHAEL_MENDOCINO`, with the unchanged shader from `75a79f76`.
Each row isolates one operation. The last two columns are output 0.

| i | Discriminating operation | Fused mean including epsilon | RN sqrt | RN reciprocal | Expected | Observed |
|---:|---|---|---|---|---|---|
| 11 | square root | 37bf710f | 3b9c8a0b | 435153e5 | 418fe9ad | 418fe9af |
| 18 | reciprocal | 3839f16b | 3bda2d70 | 4316308d | 41a8f69f | 41a8f69e |
| 41 | fused mean | 39454377 | 3c60b88a | 4291d104 | 41bad3cd | 41bad3cc |

For `i=41`, rounding `3dd22000 * 3ae38e39` before adding `3727c5ac`
gives `39454378`. The RADV shader dump shows `v_mul_f32` then
`v_add_f32` there. The accumulator loop already used `v_fmac_f32`.
Decorating the mean with `NoContraction` changed this compilation to
`v_fma_f32`. Decorating just the accumulator left the discrepancy.
This is compiler evidence, with no guarantee for other drivers.
[The Vulkan precision tables](https://docs.vulkan.org/spec/latest/appendices/spirvenv.html)
allow inherited multiply/add precision for GLSL.std.450 Fma, inherited
reciprocal-of-inverse-square-root precision for Sqrt and 2.5 ULP for
binary32 division on these denominators. Requiring a single rounding
for FMA is the purpose of
[VK_KHR_shader_fma](https://docs.vulkan.org/refpages/latest/refpages/source/VK_KHR_shader_fma.html).

I varied the mean decoration (F), integer square root (S) and integer
reciprocal (R) independently on the GPU. Each of the three examples
above gave the expected word exactly when the corresponding change
was present in the eight builds. Each other column stayed +0. Here
are differing outputs over all `i=1..4096`, one dispatch per width.

| Width | Original | R | S | SR | F | FR | FS | FSR |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | 873 | 554 | 427 | 0 | 873 | 554 | 427 | 0 |
| 96 | 928 | 676 | 602 | 267 | 776 | 490 | 391 | 0 |
| 576 | 998 | 675 | 632 | 237 | 881 | 553 | 417 | 0 |

Here F also marks the accumulator, which only adds a single square
to zero in this test. Width 32 scales the total by an exact power of
two in the measured range. llvmpipe and Apple M5 Pro Metal (safe
math and precise functions) matched the integer oracle for every
word with their original arithmetic. This grid exercises inexact
roots, reciprocals and means. It leaves nontrivial summation and the
full range of exponents to separate tests.
[Replay](running.md#sparse-rmsnorm).

### Separate square root and reciprocal

The current [shader library](../kernels/vulkan/rn32.spvinc) uses 32-bit
integer operations on the input word. Let a positive finite x be
`m·2^(E−182)`, with `2^23 ≤ m < 2^24`. E is the normalized biased
exponent plus 32, including for subnormals. Reciprocal exchanges
signed zeros and signed infinities, retaining sign. Square root
preserves both zeros and +∞. Both return canonical quiet NaN on NaN
or invalid inputs. Flags are unobserved.

* Reciprocal. For E from 31 through 284, divide `2^47` by m and
  round the quotient to nearest, then add `(284−E) << 23`. A carry
  into exponent 255 produces infinity. E below 31 always overflows.
  For E of 285 or 286, divide `2^46` or `2^45` by m to round once
  in units of `2^-149`. There are no half ties. An odd multiple of
  m cannot equal a power of two that large. Three divisions suffice
  by appending two zero bytes after an initial 32-bit dividend.
* Square root. Let `p = (E + 95) mod 2` and `N = m << (23 + p)`.
  Restoring two bits at a time yields `q² + r = N`, `0 ≤ r ≤ 2q`.
  For a next digit d in [0,3], compare `4r+d` to `4q+1` to decide
  between `2q` and `2q+1`. Increment the final q exactly when
  `r > q`, since `(q+1/2)² = q²+q+1/4`. Pack with biased exponent
  `floor((E+95)/2)`. The smallest nonzero result is normal.

[The assembler step](../tools/llm_spirv.py) shares these operations
across RMSNorm, online attention, softmax and SwiGLU. It checks the
rounding decorations, including the reductions in attention. The
GLSL FMA behavior still needs driver-specific verification.

Reproduced under stated assumptions after the repair on the 9950X.
The assembled RMSNorm SHA-256 is
`2fe2d3f98f868e5cc85bebf7ef26a9af0354a1ca0c22d945036d341de7cf3dd1`.
The three sparse grids matched on RADV and llvmpipe. The RADV replay
matched all prompt, token and stride cases above (15,570,498 compact
output words per stride policy). This only demonstrates agreement
for these cases and this implementation. It does not give a
correct-rounding guarantee for the model or a throughput result.

### Every input word for the two Vulkan helpers

Independently verified by exhaustive comparison for the isolated
binaries on the AMD iGPU on the 9950X. The
[raw interval log](../tests/cross/rn32-radv.txt) gives the revision,
compiler, assembler, Mesa driver, host binary and SPIR-V hashes. Each
operation covered `[0,2^32)` in sixteen successive disjoint ranges of
`2^28` words. Each range comprised 256 GPU dispatches with new inputs,
an impossible output sentinel, source readback and 64 guard lanes.
All 4,294,967,296 output words per operation matched the
[host oracle](../tests/cross/rn32_vectors.h) including sign and the
specified canonical quiet NaN (`7fc00000`). Host references use
Clang binary32 division and `sqrtf` in RN with gradual underflow.
Surface IEEE exception flags, traps and NaN payload propagation are
outside the contract. The Vulkan launcher compares the arrays
directly. Swapping in the reciprocal module for the square-root
test rejected every lane of `[40000000,40100000)`. Software Vulkan
only ran the 1,048,576-case sample per operation.

This exhausts the two isolated invocations. Inlining with other code
can affect compiler choices. The checks do not prove a driver, test
all devices or cover all values of the composed kernels.
[Replay](running.md#vulkan-unary-words).

### Explicit FMA contract on the AMD host

The portable build still uses GLSL.std.450 Fma. A second build uses
`OpFmaKHR` and requests the 32-bit `DenormPreserve`,
`SignedZeroInfNanPreserve` and `RoundingModeRTE` execution modes in
each inference shader. [The test host](../tests/kernels/vulkan_llm.h)
requires
[shaderFmaFloat32](https://docs.vulkan.org/refpages/latest/refpages/source/VkPhysicalDeviceShaderFmaFeaturesKHR.html)
and checks the [float controls](https://docs.vulkan.org/refpages/latest/refpages/source/VkPhysicalDeviceFloatControlsProperties.html)
before creating the device. There is no payload guarantee or promise
of exception flags. Enabling the modes does not constrain the error
of a polynomial approximation.

Reproduced under stated assumptions. On the 9950X with RADV 26.3.1
this build passed the sparse RMSNorm checks, the synthetic shaders
and the pinned 1,928,472-word model comparison. The validation layer
1.4.363.0 with synchronization checks reported no errors on these
tests. Token 9384 and the full 15-case grid at both strides matched
the CPU directly. The strict RMSNorm test rejected llvmpipe 26.3.1
for missing `VK_KHR_shader_fma`. Software testing there used the
portable path. See the [run guide](running.md#strict-vulkan-inference).

### Device and queue bounds

Refuted as general host code by inspection at `81453ccb`. In
`vulkan_llm_smol.c`, let the first family count query return 17.
The second passes 17 again with storage for just 16
`VkQueueFamilyProperties`. The
[API](https://docs.vulkan.org/refpages/latest/refpages/source/vkGetPhysicalDeviceQueueFamilyProperties.html)
treats the supplied count as the capacity. This is a missing host
bound, independent of the previously reproduced arithmetic errors.
The test system did not report 17 families. With nine devices the
same runner only asks for eight and rejects `VK_INCOMPLETE`.
The transformer and autoregressive runners read device 0 without a
nonempty check. Several paths lack a check for missing compute
queues. Empty inventories and unavailable queues must fail before
use. No numerical result is inferred from a selection failure.

The six inference harnesses now share
[bounded selection](../tests/kernels/vulkan_queue.h). `make vulkan-queue`
uses [synthetic inventories](../tests/kernels/check_vulkan_queue.c),
including nine devices with the sole compute family at index 16 on
device 8. Missing devices, mismatched kinds, incomplete enumeration
and absent compute queues are rejected. The stub also passed
`clang -O1 -fsanitize=address,undefined` on the 9950X.
The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
which [hides it from UBSan](compiler-audit.md).
The strict synthetic
suite and pinned model comparison still passed after the change.
These tests exercise bounds and selection. They do not imply
physical access to an installation with that many queues.

### Restoring square root proof

[`sqrt_correct`](../AsIf/Float/RestoringRoot.lean) quantifies over
`BitVec 32` with no hypotheses. Its observable is the output
magnitude and sign word from the integer model, equal to the
project's `IEEE754.fsqrt` with RN and quiet NaN `7fc00000`. This
covers negative inputs, both zeros, subnormals, infinities and
all NaN words. [`normalize_spec`](../AsIf/Float/Unary32.lean)
derives `value(x)·2^33 = m·2^E`, including the variable left
shift for a positive subnormal.

For the 32-bit shift register initialized to w, the loop
[invariant](../AsIf/Float/Radix.lean) after i steps is
`w·4^i = (q²+r)·2^32 + digits` with `digits < 2^32`,
`r ≤ 2q` and `q < 2^i`. The proof bounds the intermediate
values, obtains the neighboring grid points from the final
root and reduces rounding to the existing squared midpoint
theorem. It models the arithmetic of the shader, including
discarded register bits. It assumes no native evaluation and
does not decode SPIR-V or the driver-generated program.
Replay with `make proof` and `make replay`.

### Reciprocal proof

[`recip_correct`](../AsIf/Float/Reciprocal32.lean) proves the
output word of the three-division model agrees with
`IEEE754.fdiv binary32 .rn 0x7fc00000 0x3f800000` on every
`BitVec 32`. Let D be the input magnitude in units of the smallest
subnormal and j the output spacing exponent. The integer numerator
C above satisfies `(D·2^j)·C = m·2^298`. The proof transfers the
quotient cell and midpoint test along this equality. It covers
the exact upper edge of a binade, the virtual overflow point, and
a quotient on the subnormal grid without a second rounding.
The odd factor argument rules out ties for these reciprocals.
It does not exclude ties in division with a general numerator.

The [prefix division proof](../AsIf/Float/Radix.lean) derives the
quotient and remainder after each appended zero byte. Word extraction,
selects, bitwise packing, the SPIR-V module and the compiled instruction
sequence remain distinct from this arithmetic proof.

## Two tests that accepted the wrong experiment

Refuted for the inherited CLM-021 greedy decode and overstated
for CLM-019 logit coverage. The [history test](../tests/inference/history.sh)
runs the drivers from `75a79f76`. On the 9950X, prefix length 41, suffix length
4, eight requests and eight pool participants, the first decision of
request 0 is 379 on both layouts. The remaining seven IDs are all zero.
Both loops pass a null score buffer until the last feed and both
`forward_token` implementations return 0 on that path. Across requests
56 of the 64 IDs are thus constants. The reported hash `b493a82063dae7af`
covers eight ninth rows after feeding the first choice and seven zeros.
It does not describe greedy continuations. Whatever the wall times for
that computation, they cannot establish greedy serving speed or TTFT.

A control changes just those two pointer conditions to always request
scores. Request 0 becomes `379 28 504 260 379 314 253 253`. All 56
formerly hardwired IDs differ. The two layouts still agree on the IDs
and the eight ninth rows (hash `ea0e5f9a2251f6e0`). This control can
still miss intermediate score and cache differences. The separate
four-request sampling test uses a different driver.

For the original CUDA host branch, toggle the low bit of the first
serial logit before the first argmax, from `c02f6560` to `c02f6561`.
The old comparison still prints `EXACT_6SILICON_MATCH` and exits 0.
Repeated writes erase 23 rows, or 1,130,496 scores per layout, before
the comparison. The last 49,152 words, tokens and cache agree. This
reproducer uses no NVIDIA device. The device path also allocates a
single host row per layout and overwrites it before the final check.

### Cache validation and model cleanup

At `a87c2d07` a single all-zero trial with one live position and stride
two passes both `replay.controls` and `schedules.normalize` after
overwriting K[0] with `7fc00000` or V[0] with `ff800000`. The
[mutation test](../tests/inference/corrupt.py) reproduces this in
optimized Python too. A comparison with a finite trusted stream
would catch the difference. The C producer already checks finiteness.

In the inherited C loader, a missing output matrix makes
`output_weight` an alias of `token_embd`. The cleanup frees the latter
then reads both pointers to decide whether they were equal. The lifetime
of the referenced object has ended by then. The equality decision
belongs before either free. This is a source-level defect. Successful
execution with the tied file provides no evidence that indeterminate
pointer values are safe to read.

## An invisible rotary key can change a later decision

CLM-026. Refuted for the implication from equal prefix scores to
interchangeable caches in this Q4_0 runtime. This is an existence result.
[Replay](running.md#rotary-key-intervention) with code at `98330995`
and the pinned 135M file above. The model uses this project's attention,
activation quantization and projection order. The example makes no claim
about the original training model, typical prompts or answer quality.

Start from token ID 49151. Greedy choices are 281 and 260, so the live
cache represents IDs [49151, 281]. All 98,304 prefix score words agree,
including signs of zeros. Both runs use nearest-even binary32 throughout.
Override just layer 20, KV head 0, position 1, channel 30 (zero based).
With unrotated pair `4007b9d8 3ed66800` and table entries `3f7fff54
3b947d8d`, the three plausible evaluation orders for `xc − ys` give

| Evaluation with R denoting one rounding | Cached word |
|---|---|
| R(R(xc) − R(ys)) | `40079a66` |
| R(xc − R(ys)) | `40079a65` |
| R(R(xc) − ys) | `40079a66` |

The adjacent words differ in two bits. All other prefix K and V words
agree. [Resume](../tests/inference/resume.c) in one strict decoder,
copying all heads' K and V histories into a new stride and
checking that the live prefix stays unchanged. The ordinary third input
260 yields identical next scores and appended K/V. To search for a
distinguishing continuation we tried integer IDs in ascending order.
IDs 0 through 154 agreed. 155 was teacher forced. It was selected
using the Zen 5 contracted prefix below. A repeat with only one altered
key on Apple silicon also first differed at 155. There was no random
sampling in this search.

| Quantity on consuming 155 | Strict | Single contraction |
|---|---:|---:|
| Layer 20 query head 0 dot with key at position 1 | `c034ecce` | `c034ecd2` |
| After scaling by 1/8 and rounded log₂(e) | `bf028283` | `bf028286` |
| Scaled polynomial weight | `3cb3cb1b` | `3cb3cb19` |
| Denominator and reciprocal | `3f91c59b 3f60ca20` | `3f91c59b 3f60ca20` |
| Attention output channel 40 | `be3c0000` | `be3bffff` |
| After division by scale 1/128 | −23.5 | −23.499998092651367 |
| Nearest integer, ties even | −24 | −23 |
| Logit 248 | 26.571735 | 26.563293 |
| Logit 250 | 26.493053 | 26.663536 |
| Greedy choice | 248 | 250 |

The dot, scaled dot, polynomial weight, denominator and reciprocal in the
table are reconstructed from recorded inputs using integer arithmetic.
The probe captures the resulting attention outputs and Q8 codes directly.
Of 576 attention words, 18 changed. Of 18 quantizer records, only
one code byte changed, along with its derived block sum. The first
different newly appended K and V words occur at layer 21. In those rows
1,728 K words and 1,727 V words differ across the layers. All 49,152
scores changed. Token 248 and 250 exchanged first and second place.
At unit temperature, full-vocabulary softmax total variation distance
was approximately 0.046051 (binary64 estimate). That is a distribution
comparison for one selected context.

[Interventions](../tests/inference/intervention.py) run in both
directions. Restoring the original code and its sum restores the entire
next score vector and newly appended rows. Altering only this code in
the unmodified strict computation reproduces the alternate rows.
Flipping just bit 0 of the strict key has no effect on those results.
Flipping bit 1 alone gives the alternate rows (two ULPs). The
[integer reconstruction](../tests/cross/attention_word.py) checks the
rotation, all nine attention heads and all quantized blocks from the
observed layer inputs. This verifies the specified finite arithmetic on
that tile. It shares the target polynomial constants and does not prove
the upstream projections, accuracy of softmax or the rest of the model.
The regression rejects truncated tiles and corrupted Q8 data even under
`python -O`. The strict intervention also passed on the 9950X with GCC 16.2,
Clang targeting x86-64-v3, Clang full LTO with lld 23.1.5 and a separate
Clang ASan/UBSan build. All used the same x86 normalization object.

### Compiler-dependent mechanisms

At `-O3 -fno-fast-math -ffp-contract=fast -fno-lto`, only the compiler's
permission to contract changes relative to the strict native builds.
Actual contraction choices differ. Clang 23.1.5 on the 9950X emitted
`vmulps` and `vfmsub231ps` in the rotation, versus two `vmulps` and
`vsubps` with contraction off. Comparing extracted `.text` sections
confirmed the line-table builds matched their plain counterparts.

| CPU and compiler | Changed prefix keys | Specified key | Strict decoder with this cache, input 155 | Entire contracted run |
|---|---:|---:|---:|---:|
| 9950X, Clang 23.1.5 | 733 | `40079a65` | 250 | 250 |
| M5 Pro, Apple Clang 21.0.0 | 326 | `40079a66` | 248 | 250 |

All prefix logits and V agree with strict on both CPUs. Both contracted
runs yield the same alternate logits as the strict decoder with
one modified key. Only the 9950X contracted cache produces those
logits in the strict decoder. In that decoder, restoring just the
specified key in the 733-word intervention restores the full strict
result. The key is sufficient under the stated conditions. It is not
necessary for a token change when downstream arithmetic also changes.

In the 9950X contracted build, the [probe](../tests/inference/intervene.c)
without intervention matched all ordinary output words. Attention
channel 40 was `be3bfffd`. Restoring the key changed it to `be3bfffe`,
still on the −23 side. On the M5 the probe itself perturbed two other
K words (stride-three indices 11593 and 11597). Scores and V remained
identical. Its recorded channel was `be3bfffe` with or without the key
override. Restoring only the Q8 code and sum in each probed build
restored the strict logits. The M5 probe therefore supplies evidence
about an instrumented execution. We cannot infer the exact unobserved
arithmetic from equality of its logits.

### A failed append can look like token zero

At `1113b628`, the [paged driver](../kernels/x86_64/llm_smol.h)
used zero for a failed copy-on-write allocation, successful prefill
without scores and a valid greedy token. The sampler in
`tests/kernels/llm_smol_serve.c` ignored this return value.
A stale probability vector could therefore drive the next decision.

Minimal control reproduced on the 9950X with Clang 23.1.5, `-O2 -march=native
-fno-fast-math -ffp-contract=off -pthread`. Set up one physical page
of size two with one layer, one KV head and one live position. Fork
that prefix, leaving both references live. Give the child an output
buffer `[1,0]` and append at position one. This fails before any
model weights are read. The observed return was 0, equal to the argmax
of the unchanged buffer. The pool stayed full with two references and
the child's live length remained one. Even checking the token against
those scores misses the failure.

### Broken legacy Vulkan comparison

At the same revision, `python3 tools/compare-smol.py` in the root
shell produced the CPU dump but failed with Vulkan exit 2. The script
injected writers and passed `MODEL PATH`. The revised Vulkan driver
takes `MODEL --trace PATH`. This regression followed the introduction
of full choice traces. The inherited final-buffer comparison and the
new full trace have different sizes. Neither is evidence for all
intermediate hidden states.

### When a fresh trace was missing

Refuted at 45848cb4. The new validation work itself introduced
three ways to accept a wrong comparison. These files were absent from
the inherited baseline. The [model-free regression](../tests/inference/test_smol_gate.py)
uses a temporary directory, a CPU stub returning zero words, an all-tied
distribution with greedy token zero, and a copy of the reader with the
two test digests substituted. It runs the real Make recipe and comparison
logic. To reproduce the individual defects at that revision, use its
recipe or reader with these fixtures.

* Prepopulate `build/inference-soft.words` with a valid trace, then
  substitute a device executable that returns success without writing.
  Make succeeded and compared the previous run. Removing the file made
  it fail. An incorrect model also reached the device before rejection.
* Change logit one from +0 to −0. The first token still wins.
  `--compare wrong.words` failed. Adding `--compare good.words` made it
  pass by replacing the first argument list.
* Hard-link `alias.words` to `wrong.words` and add `--write alias.words`
  to the failing invocation. Resolving paths missed the common inode.
  The reader overwrote the fault with its reference before comparing it.

Now the fixed-model targets check the weights first. Each device run
uses a new private directory. The reader checks all requested files
before atomically replacing an output and rejects input aliases. The
last successful result may still be present after a failed invocation.
Only use it with the corresponding successful run. These checks assume
stable input files throughout a run.

In `9de4a352` the [Vulkan driver](../tests/kernels/vulkan_llm_smol.c)
also required the requested device type, poisoned every output choice
and current K/V row, and rejected nonfinite entries before continuing.
On the 9950X with Clang 23.1.5 and Mesa 26.3.1, the AMD integrated GPU
(`1002:13c0`, driver `06803001`) in both ordinary and strict modes and
llvmpipe (LLVM 21.1.8) in ordinary mode each agreed with the CPU on
all 24 decisions, 1,179,648 scores and 374,400 words per final cache.
Trace SHA-256 was `e447b7decba2ff96f8fd85bac0e45c30888e36745fb1ca50cb62159d3a479197`.
Both reversed device requests failed with `VK_ERROR_FEATURE_NOT_PRESENT`.
A one-token control with ID 9384 and 17 padding positions matched after
checking and removing padding on both ordinary paths.

The [optional device controls](../tests/inference/smol_device_controls.py)
validate the modified SPIR-V before execution. Dropping the first K or V
store at position zero, or omitting only vocabulary row 49,151 at the
first choice, each caused llvmpipe to fail before emitting a trace.
The last row lost the greedy decision. An unchanged token cannot certify
even that its score was computed. The trace excludes transient hidden
states and does not establish general cache interoperability. See the
[replay instructions](running.md#physical-model-traces).

## Page selection after loop vectorization

Refuted for a compiled path of CLM-021. The generic paged attention
loop in `75a79f76` and `d7c4b97f` can read the wrong page for an active
token on the 9950X. The [one-head reproducer](../tests/inference/page_tail.c)
sets all scores to zero, makes just the last value nonzero and checks
the expected mean. With one token per page and two live tokens the
first output is zero instead of one. This needs neither a model nor
a shared or shuffled page. A two-layer synthetic model with seven-token
pages independently exposed the problem at position seven. It occurred
with and without last-layer prefill pruning.

The [standalone reduction](../tests/llvm/page_lookup.c) uses ordinary
C pointers and integer arithmetic. The identity page table should give
row j for every live j. With Clang 23.1.5, `-O3 -march=native` on the
Ryzen 9 9950X, the second row again addresses row zero. In optimized
LLVM IR the first eight-lane masked gather reads a vector of pointers
built by inserting the table base into lane zero and shuffling with
a zero mask. Position remainders vary across lanes. The page index
therefore belongs to the first position in the group. This already
fails before instruction selection. No as-if pass was loaded.

In both revisions the one-head test lost the last row in 250 of the
1,024 combinations of live length n and page size B from 1 through 32.
For each combination the failure matched exactly

```text
floor((n−1)/B) ≠ floor((8 floor((n−1)/8))/B).
```

The same tests passed with `-fno-vectorize`, with GCC 16.2.0 on the
native target and with Clang targeting baseline x86-64 or x86-64-v3.
The [two-head basis test](../tests/inference/page_order.c) passed on
the broken native build too. Its caller and optimization context differ.
The inherited synthetic test, including B = 4, also passed. Neither
those passes nor a proof about an abstract page lookup establish that
the machine program selects the right page. Treat earlier results as
specific to the exercised callers. The older comparison covered only
its reported page sizes and sequence lengths.

A separate x86-64-v4 build failed during compilation. The transformer
header used AVX-512F intrinsics but inherited their declarations from
an include conditional on AVX-512 VNNI. Adding `-include immintrin.h`
allowed its 1,024 one-head cases to run and pass. That control changes
the compilation environment. [Reproduction instructions](#replay).

Both the softmax and transformer reduction trees also used
`_mm512_extractf32x8_ps` under the AVX-512F condition. Clang rejected
both with only AVX-512F enabled because this extraction requires DQ.
The corrected headers take the high 256 bits as four 64-bit elements
and reinterpret them as eight floats. The casts leave all bits
unchanged and introduce no floating-point conversion. The compile-only
[probe](../tests/inference/attention_isa.c) instantiates both paths
and the quantizer, including in the baseline-ISA CI suite. No AVX-512
execution is required there.

### Walk a contiguous run within one page

For a tile starting at c and slot k, maintain
`logical * B + offset = c + k` and `offset < B`. Take the shorter
of the remaining live tile and the remainder of this page. Each
pointer then advances by a constant head stride. When the run finishes
the page, advance the page and reset the offset to zero. Both run
lengths are positive, so progress is strict. The invariant carries
across tiles and restarts at each head. No active lookup needs a
division or a remainder. The 16-token path keeps its separate fast
case. The order of every reduction stays fixed.

On the 9950X, the attention function in the two-head probe went from two
`udiv` and two `urem` sites in optimized LLVM IR to none. This is
a code inspection result. The new loop has branches whose cost
depends on page size. The native and baseline x86-64 builds passed
the [one-head matrix](../tests/inference/page_tail.py) and 8,320
basis cases at page sizes 1 through 65. Each value row in the basis
test is a different coordinate vector. Two queries give uniform
weights and weights proportional to 1,2,1,2,… respectively, so the
expected outputs use neither the production page walk nor its
exponential implementation. The test detects a missing, repeated
or wrongly weighted row. A simultaneous permutation of keys and
values may be invisible to these sums.

The SmolLM2 Q4_0 tests on the 9950X also passed with the new page walk. The
greedy test compared all 64 choices, 3,538,944 scores and 2,442,240
live words in each cache plane. The serving test compared 3,145,728
logits and 1,244,160 live words per plane, separately for page sizes
7 and 16. Prior successful runs in these calling contexts cannot
rule out the smaller failing case above.

On the M5 Pro, Apple Clang 21.0.0 with the same C and floating-point
flags and its default Arm target passed both page matrices. The
standalone compiler probe also passed at (B,n) = (1,2) and (7,8)
there. Those two calls do not characterize the full compiler range.

## Replay

These commands need the pinned Q4_0 model or the AMD GPU where noted. The
[run guide](running.md#smollm2-weights) covers setup.

Prompts, prefill schedules and padding, on the CPU and then on RADV:

```sh
make smol-alias build/smol-words inference-vulkan
python3 -B tests/inference/schedules.py --threads 2 --save build/serial >build/schedules.jsonl
cmp tests/inference/schedules.jsonl build/schedules.jsonl
VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json" python3 -B tests/inference/device.py \
  build/test-vulkan-llm-smol --padding 17 --control build/serial
```

`--token 9384` selects the minimal historical failure. `--software` with
`lvp_icd.x86_64.json` selects llvmpipe. To compare another compiler, build
`tests/inference/trace.c` separately and pass `--binary FILE --compare build/serial` to
`schedules.py`.

The inherited RMSNorm shader and its eight variants, on RADV. The first Python command is
expected to fail:

```sh
make build/test-vulkan-llm-rmsnorm
git show 75a79f76:kernels/vulkan/llm_rmsnorm_32.spvasm >build/old-rms.spvasm
spirv-as --target-env vulkan1.1 build/old-rms.spvasm -o build/old-rms.spv
export VK_DRIVER_FILES="$AS_IF_ICD_DIR/radeon_icd.x86_64.json"
python3 -B tests/cross/rms_rows.py build/test-vulkan-llm-rmsnorm build/old-rms.spv
python3 -B tests/cross/rms_ablation.py
```

Every input word of the square root and reciprocal helpers, on RADV:

```sh
make rn32-vulkan
for op in sqrt reciprocal; do
  for n in 0 1 2 3 4 5 6 7 8 9 a b c d e f; do
    end=$(printf '%x' $((0x${n}0000000 + 0x10000000)))
    build/test-rn32-$op build/rn32-$op.spv --words ${n}0000000 "$end" || exit 1
  done
done
```

The inherited page lookup, in Bash on a CPU with AVX-512. Each program exits nonzero when
it reads the wrong page. Add `-fno-vectorize` for the control:

```bash
mkdir -p build/pages-old
for h in llm_paged_attn llm_transformer llm_rmsnorm llm_quantdot; do
  git show 75a79f76:kernels/x86_64/$h.h >build/pages-old/$h.h
done
cc=(env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -O3 -march=native
    -fno-fast-math -ffp-contract=off -fno-lto -Ibuild/pages-old)
"${cc[@]}" tests/llvm/page_lookup.c -o build/page-original
"${cc[@]}" tests/inference/page_tail.c -lm -o build/page-tail-old
build/page-original 1 2
for b in {1..32}; do for t in {1..32}; do build/page-tail-old "$b" "$t"; done; done
```
