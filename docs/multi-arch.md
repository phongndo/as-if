# Coverage on each architecture

The same rounding theorems are used with several instruction sets. The
arithmetic lives in [`AsIf/Float`](../AsIf/Float/IEEE754.lean) and each
backend model imports it. This page says, for each target, what has a Lean
model of its instructions, what has run, and what remains assumed.

This comparison concerns semantics and execution coverage. The [linked CPU
images](machine-code.md), [PTX math modules](ptx.md), [TPU texts](tpu-text.md)
and [binary32 port sweeps](math-audit.md#what-the-vector-and-device-sweeps-observe)
are separate experiments with different programs.

| Target | Lean model | Bytes in the proof | Execution |
|---|---|---|---|
| x86-64 AVX-512 | [Decoder and steps](../AsIf/X86/ISA/State.lean) | Checked against the assembled object | Run on Zen 5, and [the instruction model is compared with the CPU](x86-isa.md) |
| AArch64 NEON | [Decoder and steps](../AsIf/AArch64/ISA.lean) | Checked against the assembled object | Run under QEMU in CI. Runs on an M5 Pro are [described separately](apple-silicon.md) |
| RISC-V RVV 1.0 | [Decoder and steps](../AsIf/RISCV/ISA.lean) | Checked against the assembled object | Run under QEMU in CI. No physical RISC-V result exists |
| AMD RDNA 2 | [One 41-dword program](../AsIf/GPU/AMDHypot.lean), and the [BF16 shaders](gpu.md) | Compared with what RADV compiles | Run on the integrated GPU of the Ryzen 9 9950X |
| NVIDIA PTX | [A lane function and a ballot](../AsIf/GPU/PTX.lean) | None | [CUDA runs on a T4](accelerators.md#physical-t4-pilot) cover other kernels |
| Apple Metal | [Online softmax arithmetic](softmax-index.md#a-running-sum-can-change-while-the-winner-stays-fixed) under stated rounding assumptions | None | [Recorded M5 Pro comparisons](softmax-metal.md) and [other drivers](apple-silicon.md) |
| TPU | [Lists of products and a lane function](../AsIf/TPU/MXU.lean) | None | [A v5e run](accelerators.md#physical-v5e-pilot) covers other code |

## From an ELF symbol to an execution theorem

Look up `as_if_axpby_rvv_step` in the [byte bindings](../tools/byte-bindings.txt)
and the [execution theorems](../tools/leaf-contracts.txt). The first row
for this symbol tells you which Lean constant to compare with which object.
The second identifies the assembly source, expected digest, proof module,
decoder result and execution theorem. This last distinction matters. A
proof of what a list of instructions does is useful here only if the list
is the one the decoder gets from those bytes.

`make portable-objects` [reassembles](../tools/portable_bytes.py) every
object in a fresh, private directory, [checks the recipes](../tools/leaf_contracts.py) and [extracts](../tools/check_text.py)
each named function. It generates `build/leaf/CheckObjects.lean`. For
each symbol `s`, `object_s` proves equality with the extracted byte list
by kernel reduction. `Extracted.s` then instantiates the reviewed
[execution statement](../tests/isa/LeafContracts.lean), including all its
hypotheses. There are two forms.

| Original statement | What the generated theorem says for the extracted bytes $b$ | [Inventory](../tools/leaf-contracts.txt) |
| --- | --- | ---: |
| $P(\mathrm{code})$ | $P(b)$ | 94 |
| A decoder equality and $P(\mathrm{ops})$ | $\exists p,\; \mathrm{decode}(b) = \mathrm{some}(p) \land P(p)$ | 42 |

In the second form the same program works for every initial state in
$P$. Inspect the actual proposition after the build, for example with

```sh
printf 'import CheckObjects\n#check Extracted.as_if_axpby_rvv_step\n' |
  LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/build/leaf" lean --stdin
```

The [audit](../tests/isa/AuditObjects.lean) reopens the module and checks
the proof references, the full proposition and its literal bytes against a
second extraction. [Negative controls](../tests/isa/leaf_controls.py)
include true propositions that silently continue to execute the old
instruction list. The Lean kernel can accept these. The audit must refuse
them. A fresh kernel replay covers the generated module and its imports.

Why name the symbol if the code is equal? The [136 entries](../tools/leaf-contracts.txt)
contain 134 distinct bodies. AXPBY and the top-two expert merge have identical
code on both x86 and Arm, one pair per target. Byte equality alone cannot
decide which contract was intended. Swapping the pair leaves the bytes
unchanged and fails the provenance check. It need not change the arithmetic.

The partition above is by proof form. The [straight-line evaluators](../tests/isa/LeafReturns.lean)
fold the whole instruction list, treating a return as an identity step.
This could execute past a misplaced return. For 44 programs, including
two norm guards with decoding inside the execution theorem, `Returns.s`
proves that the bytes decode, the only return is last, and stopping
there yields the same state as the fold for every modeled input state.
An early, repeated or missing return fails the test. The proof stops at
the leaf and does not follow control back into its caller.

A reviewer still has to judge whether the chosen contract is the desired
one. The assembler, ELF reader and theorem selection stay outside Lean.
These checks do not establish the ISA semantics, the caller's ABI or which
code a process executed. [Linked and mapped code](machine-code.md) has its
own checks.

## What the vector models assume

All three CPU models fix the rounding mode to nearest even with subnormals
kept. The control register is part of the machine state together with a
proof that it selects this mode:

- x86: the rounding, flush-to-zero and denormals-are-zero bits of `mxcsr`
  are clear.
- AArch64: `RMode`, `FZ`, `AH` and `FIZ` of `FPCR` are clear.
- RISC-V: `frm` is 0.

The proof does not say that floating-point exceptions are masked on x86, or
that the trap enables of `FPCR` are clear. The models assume both.

No modeled Arm or RISC-V instruction writes the register. A caller that
changed it is outside every theorem, and the kernels do not check it.

The Arm and RISC-V models return the NaN `7fc00000` from arithmetic. RISC-V
hardware does the same. Arm hardware does it for a NaN operand only when
`FPCR.DN` is set, so with the usual setting the modeled NaN bits can differ.
[Recorded words show the difference](cross-audit.md#which-bits-agree-in-a-compensated-dot).

Faults, alignment, exception flags and traps are not modeled. The RISC-V
model also omits `vstart`, `vill`, tail and mask policy, register groups and
NaN boxing. Its `vsetvli` takes the longest legal length. [Shorter legal
lengths](cross-audit.md#transferring-the-proofs-to-a-legal-length) are
covered for `squares`, `dot2` and `hypot` in [`VectorLength`](../AsIf/RISCV/VectorLength.lean).
[`PairExecution.lift`](../AsIf/Optimizations/PairExecution.lean) extends the
same reasoning to TwoSum and TwoProd.

The [compensated dot identity](../AsIf/RISCV/EFTDot2RVV.lean) across all
three models requires four finite inputs **and nine finite intermediate
results**. With `7f7fffff × 40000000` and zero accumulators the product
overflows and [the stored residuals differ](cross-audit.md#which-bits-agree-in-a-compensated-dot).
The integer dot products and the guarded norm have their own contracts.
Each statement about stored words needs valid storage for the active lanes.

Many of the RISC-V and NEON equalities hold by definition, because both
models use the same scalar function. They show that the two leaves were
specified in the same order of operations. They are not independent
evidence about either processor.

## Execution under QEMU

The [driver](../tests/cross/leaves.c) compares assembly with scalar C
written from the arithmetic formulas. The [archive](../tests/cross/leaves.json.gz)
contains the images, raw output and exit status of each trial, including
controls. The [reader](../tests/cross/leaf_record.py) checks the following
coverage without executing any archived code.

| [Experiment](../tests/cross/leaves.py) | RV64GCV | AArch64 |
| --- | --- | --- |
| Entry points | 41 | 41 |
| QEMU models | VLEN 128, 256 and 512 with `rvv_vl_half_avl` off and on | `max` |
| Ordinary floating-point lengths | 0 through 22 | 0 through 20 in steps of four |
| Norm guard | 0 through 32 requested | Four lanes |
| Single-instruction arithmetic changes rejected | 180 | 183 |

Each of the 38 floating-point leaves gets 512 rows. The sample mixes ordinary
magnitudes with arbitrary words, signed zeros, subnormals, extremes,
infinities and NaNs. The two integer dots get 512 rows including extreme
inputs. The norm guard gets 4,096 rows. For each row the driver checks both
masks on active lanes. On RVV it also emits the returned length. A separate
[host calculation](../tests/cross/vl_policy.py) predicts all the lengths
from the CPU configuration and the requests.

For ordinary arrays, compare finite words, zeros and infinities bit for
bit, and NaNs by class. Check the untouched suffix bit for bit, including
canaries. The joined Arm `dot2` has its own layout with eight output words.
On RVV the ordinary leaves do not report a length. The driver issues a
separate `vsetvli` and checks the arrays after each strip. This tests the
effect of the leaf against that choice. It cannot observe a store that
rewrites a location with its original bits.

The unchanged programs run on all seven CPU configurations. Each arithmetic
edit runs on the first configuration for its target, with VLEN 128 and
the option off for RVV. [Before execution](../tests/cross/leaf_images.py)
the build checks the linked symbol against its object and the reviewed
bytes. It then checks that each mutant changes only the designated
instruction in the entire linked image, with the expected operands and
opcode. A nonzero exit alone is insufficient. Each report must contain
every label exactly once and blame only the edited leaf. One source can
contain several leaves.

### Four changes the old driver missed

[Rebuild the previous driver](../tests/cross/leaf_run.py) from `08753d34`
and link it against the same assembly and four faulty variants. Its clean
and faulty reports agree in each of these comparisons. The [retained
runs](../tests/cross/leaves.json.gz) include the original C source and
the corresponding comparisons with the revised driver. Compare clean and
faulty runs within a driver. Extending the norm requests changed the draw
sequence between versions.

| Deliberate fault | Why it passed | Observation that separates it |
| --- | --- | --- |
| RVV norm guard reports one lane for any positive request after computing the masks | The answer determined the length of its own test | For request two, all six configurations must return two. The raw length trace catches the wrong one even though every reported mask comparison passes |
| RVV AXPBY caps the request at four on VLEN 128 with the option on | Request five should update three lanes. The first step changes a fourth lane and the next step overwrites it | Compare immediately after each step |
| RVV RMSNorm squares uses `mf2` on VLEN 256 with the option off | The old generator limited these requests to four lanes | Exercise a full eight-lane strip |
| Arm RMSNorm squares skips the back edge | The old generator stopped after one block | Feed multiple blocks to the same four accumulators |

For the norm guard, a same-size identity instruction replaces the faulty
return adjustment in a paired control. [The two images](../tests/cross/leaf_images.py)
differ at just that instruction. For the strip tests the [offline
reader](../tests/cross/leaf_record.py) checks the intended replacement body
and each of the other 40 `as_if_` leaves in the [mapped text](../tests/cross/leaf_elf.py).
The width changes can alter code size. The single-instruction guarantee
above concerns the arithmetic edits.

The archive represents each of the 363 arithmetic mutants by an exact edit
of one of 14 complete images. The reader reconstructs all 377 images and
checks their digests against 407 runs. A digest relates a report to an
image in this record. Rebuilding and executing it is a separate check.
See the [run guide](running.md#cross-cpu-probes) and [tests of the
reader](../benchmarks/test_leaf_record.py).

These examples expose failures of our test procedure. The unchanged
leaves passed the samples on QEMU with default controls. The experiment
does not test every legal [vector-length policy](vector-policy.md),
faults, aliasing or other rounding modes. It omits the Arm BF16 scalar
leaf, which `make cpu-all` enumerates on Arm. There is no physical
RISC-V result.

## Norm comparison on RDNA 2

`amd_hypot_core_exact` decodes the 41 dwords that Mesa RADV emits for
[`hypot_lt_core`](../kernels/vulkan/hypot_lt_core.spvasm) and executes them
for one invocation. It returns 1 only if `hypot(x, y) < 1`, and 0 only if
that is false, for every pair of binary32 words. It may return 2, meaning
undecided. The theorem does not bound how often. The norm here is the
correctly rounded one. `make gpu-hypot-isa` compiles the shader with the
installed driver and compares the words with the proof.

The full shader settles undecided lanes in binary64, using the argument in
[`f32_widen_sterbenz_lt_exact`](../AsIf/Optimizations/HypotExact.lean). That
theorem assumes that both widened squares and the squared midpoint are exact.
The full shader has no instruction proof. `make gpu-hypot` compares the
shaders with a correctly rounded reference on 65,536 pairs that include ties
and special values:

| Shader | Mismatches, `r = 1` | Mismatches, `r = 3f800001` |
|---|---:|---:|
| FP32 guard with a binary64 fallback | 0 | 0 |
| Scaled FP32, `a * sqrt(1 + (b / a)^2)` | 4,447 | 1,955 |
| Binary64 square root narrowed to binary32 | 0 | 1 |

The counts are what the [driver](../tests/kernels/vulkan_hypot.c) prints with
RADV 26.3.1. The scaled FP32 shader accepts different inputs, so its speed is
not comparable. The last row has an error because
[narrowing a rounded square root rounds twice](hypot-audit.md).

## Cube root on RDNA 2

The Vulkan cube root was compared with CORE-MATH on all 2³² inputs. See
[the result and the signaling NaN error it replaced](verification-tiers.md#corrected-vulkan-cube-root).

## PTX and TPU models

`ptx_hypot_lane_sound` and `vpu_hypot_lt_exact` state the same fact about a
guarded FP32 comparison of a norm. When the guard is clear, the comparison is
exact, provided that the stored cut and error bounds satisfy the listed
inequalities. `ptx_warp_skip_fallback` adds that a zero ballot means that
all 32 guards are clear. These are theorems about Lean functions. They have
no connection to the text proofs of the [PTX](ptx.md#the-theorems) or
[StableHLO](tpu-text.md#the-statements) math functions.

`ptx_ftz_unsound_for_hypot` gives one input for which flushing subnormals
changes the answer.

`mxu_batch_split_invariant`, `mxu_column_tile_invariant` and
`mxu_k_tile_invariant` say that splitting the lists in a definition of matrix
multiplication does not change the fold. The definition fixes the order of
the additions. Whether a TPU uses that order is not established, and
[v5e results changed with batch size](accelerators.md#physical-v5e-pilot).

## Compiler output for four targets

`make multiarch-codegen` runs the comparison passes on
[one fixture](../tests/llvm/multiarch_codegen.ll) and compiles it for
`sm_90`, `gfx1100`, AArch64 and RV64GCV. It checks that the calls are gone
and that comparisons remain. The output is inspected as text and never run.
The passes keep the [assumptions of the math contract](compiler-audit.md).
