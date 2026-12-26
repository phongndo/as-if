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

`tools/byte-bindings.txt` lists each pair of a Lean byte string and an object
symbol. `make multiarch-text arm64-sdot-text riscv-rvv-text` checks the Arm
and RISC-V objects. A matching byte string shows that the theorem is about
the assembled leaf. It says nothing about the instruction semantics.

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

[`leaves.py`](../tests/cross/leaves.py) runs 41 entry points on each architecture and compares the
stored words with [scalar C](../tests/cross/leaves.c). The C references are
written from the documented formulas and not from the Lean models.

| | RV64GCV | AArch64 |
|---|---|---|
| CPU models | `VLEN` 128, 256 and 512, each with two legal `vl` policies | `max` |
| Lengths | 0–22 | 0–20 in steps of 4 |
| Single-instruction mutants rejected | 180 | 183 |

- The 38 floating-point leaves run 512 rows each. Operands are mostly of
  ordinary size, with raw random words, signed zeros, subnormals, the largest
  finite value, infinities and NaNs mixed in.
- The two integer dot leaves run 512 rows, including the extreme inputs. The
  norm guard runs 4,096 rows and checks both masks. On Arm it uses four
  lanes. On RVV it requests 0–23 lanes, rejects a zero return for a positive
  request and checks the reported active lanes. This probe does not check
  the returned length against the selected policy. The table's lengths
  refer to the ordinary floating-point loops.
- Finite results and infinities must match exactly. NaNs match by class.
  The ordinary array tests check canaries beyond the requested length.
  The joined Arm `dot2` case checks eight output words separately.
- The original code runs on every CPU configuration in the table.
  Each single-instruction change runs on the first configuration only,
  with `VLEN` 128 and `rvv_vl_half_avl=false` on RVV.

The reader requires the full set of driver labels exactly once and a matching
exit status. Each change must cause a mismatch only for the corresponding
entry point. The reader follows the ELF labels and resolves aliases because
one file may contain several functions. For example, a change to `rmsnorm_sq`
cannot pass by failing `rmsnorm_scale`. `python3 -B tests/cross/leaves.py --test`
checks synthetic reports and the mutation plans without using QEMU.

This is a sample, and QEMU is an emulator. The runs use the default control
register, and do not test other rounding modes, faults or overlapping
arrays. The Arm BF16 leaf is not included. `make cpu-all` enumerates it on an
Arm host.

Run it with `nix develop .#cross --command python3 -B tests/cross/leaves.py`.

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
