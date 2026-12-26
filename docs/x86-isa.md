# Shared x86-64 instruction model

`AsIf/X86/ISA/` models a subset of x86-64 used by the numerical kernels:
scalar control flow, AVX2 and AVX-512. Proofs decode real machine bytes and run
them on one machine state, so a new kernel does not need its own decoder.
The [older proofs](x86.md) of the BF16 and ggml routines use separate, smaller
models.

The decoder and the semantics are trusted. They are checked against one CPU
model by [sampled tests](#zen-5-hardware-differential-validation).

## Modules

| Module | Contents |
|---|---|
| [State.lean](../AsIf/X86/ISA/State.lean) | 16 general registers, 32 ZMM registers, 8 opmasks, five flags, MXCSR, byte-addressed memory with permissions |
| [FloatOps.lean](../AsIf/X86/ISA/FloatOps.lean) | Binary32 and binary64 arithmetic, FMA, conversions, scaling and comparisons, with the x86 NaN rules. Built on the ISA-independent [IEEE754.lean](../AsIf/Float/IEEE754.lean) |
| [Syntax.lean](../AsIf/X86/ISA/Syntax.lean) | Instruction forms, including masking and embedded rounding |
| [Decode.lean](../AsIf/X86/ISA/Decode.lean) | Byte decoder for legacy, REX, VEX and EVEX encodings, with compressed displacements |
| [Semantics.lean](../AsIf/X86/ISA/Semantics.lean) | Address and lane evaluation, deterministic `step`, memory safety (`Safe`), `Run` and `Run.unique` |

## MXCSR assumption

Instructions without embedded rounding take their mode from MXCSR. The model
always rounds these to nearest even and keeps subnormals. The state carries
that condition as a field:

```lean
structure Machine extends Core where
  nearest : mxcsr &&& 0xe040 = 0
```

Rounding control is nearest, and DAZ and FTZ are clear. Every theorem about an
`ISA.Machine` has this assumption, even when its statement does not mention
MXCSR. No modeled instruction writes MXCSR. Forms with embedded rounding use
the mode in the instruction. Status flags are not modeled.

The model also assumes that all exceptions are masked. No theorem has this as a
hypothesis. It takes the code as a list of bytes, so it also assumes that the
code is not changed while it runs.

The assumption is needed. On a Ryzen 9 9950X the bytes of two proved leaves
give other results in other modes:

| Input | MXCSR | Proved result | [41-byte root leaf](../kernels/x86_64/wide_root.S) | [47-byte parallel leaf](../kernels/x86_64/wide_parallel.S) |
|---|---|---|---|---|
| `3f800001` | `5f80`, round up | `3f7fffff` | `3f800000` | `3f800000` |
| `00000001` | `1fc0`, DAZ set | `64b504f3` | `7f800000` | `ffc00000` |

Both MXCSR settings violate the [state invariant](../AsIf/X86/ISA/State.lean).
`make x86-isa` exercises the
[instruction harness](../tests/isa/x86_capture.py) under the default mode.
It does not repeat the two altered-MXCSR leaf runs above. In particular,
clearing mask `0xe040` constrains rounding and subnormal handling but does
not establish that all exceptions are masked.

## Zen 5 hardware differential validation

[The retained capture](../tests/isa/zen5.vectors) came from a Ryzen 9
9950X on z using the harness and assembly at `13bf30fa`. It holds
**206 observations across 134 distinct code sequences**. Four labels split into
two pairs that share one routine per pair. Most other repeats use two masks,
including on unmasked instructions.

* `make x86-isa-record` hashes the capture and compares every recorded
  sequence with its linked ELF symbol through the associated end label.
  It replays all observations on the model without executing AVX-512.
  The [reader](../tests/isa/x86_capture.py) also submits malformed,
  partial and corrupted streams and requires specific failures.
* `make x86-isa` runs the [assembled code](../tests/isa/x86_isa.S)
  through the [native harness](../tests/isa/x86_isa.c) again. Both
  paths check all ordered input fields including actual code, mask and
  widths against the fixed inventory. [Lean](../tests/isa/X86ISA.lean)
  requires the first return to end the block and compares **9,364
  output bytes** against execution of the decoded instructions before
  return. The stored output is never used to predict the result.

Cases include FP32 and FP64 basic arithmetic, selected FMA variants,
embedded rounding, conversions, comparisons, min/max, permutations,
masked operations, scaling by powers of two, integer arithmetic
and opmask logic. The inputs include infinities, subnormals, signed zeros,
quiet and signaling NaNs. The exact inventory is in the capture.

This capture does not cover integer SIMD shifts, integer bitwise operations, `kandn`, `knot` and
broadcasts from general registers. The second one below has `VPSRLD`, `VPANDQ` and
`VPBROADCASTD`. Both are samples. They do not exhaust instructions, operands, faults, flags,
addresses or scheduling, and they use the default MXCSR.

### Instructions of the Q4 tiles

The [tiles for quantized weights](q4-columns.md#the-tile-from-its-machine-code) need eleven more
forms: loads with `VMOVAPS` and `VMOVDQA64`, `VPSRLD` by a constant, `VPXOR` and `VXORPS` on 128 bits,
`VBROADCASTI32X4` from an address relative to RIP, and `MOV`, `SHL`, `NEG`, `DEC`, `ADD`, `PUSH` and
`POP` on integer registers. They also use forms that the first capture does not have.
[A second capture](../tests/isa/zen5-zmm.vectors) from the same kind of CPU covers all of them,
but not the jumps and `NOP`.

[x86_zmm.py](../tests/isa/x86_zmm.py) chooses the inputs and [x86_zmm.c](../tests/isa/x86_zmm.c) runs
one instruction for each record, with a given state of the 16 integer registers, five flags, 32 vector
registers and 512 bytes of memory. [X86Zmm.lean](../tests/isa/X86Zmm.lean) then decodes the
instruction, runs `step`, and compares the whole state and 64 bytes on each side of the memory.

- 4454 records match the model. In 554 of them the CPU faults, for example because the address of
  an aligned load is not a multiple of 64. The model forbids exactly these.
- 55 codes of similar instructions are refused by the decoder, with other lengths, masks, counts or
  operands.
- 43 wrong rules are planted, and the records find each of them: for example a load that needs no
  alignment, a shift count modulo 32, and `VPDPBUSD` with signed bytes from the wrong operand.
- `SHL` leaves OF undefined for a count other than 1. 193 records have such a flag, and it is not
  compared.

`make x86-zmm-record` compares the records with the model and needs no AVX-512. `make x86-zmm` first
runs the same inputs on this CPU, which has to give the same records. The inputs are a sample.

### Subtraction and the NaN sign

Subtraction must propagate a NaN operand before negating it. In lane 12 of
`vsubps`, `ff800000 − 7fc00009` produced `7fc00009` on the 9950X, and
[FloatOps.lean](../AsIf/X86/ISA/FloatOps.lean) agrees. The check injects
`ffc00009`, the result of negating first, and requires a mismatch.

## Distance kernels proved on this model

`make hypot-text` compares the bytes in each theorem with the object, the
linked binary and the mapped memory.

| Symbol | File | Bytes | Lean proof | Scope |
|---|---|---:|---|---|
| `as_if_hypotf_lt_block16` | `kernels/x86_64/hypot_lt.S` | 121 | `HypotBlock.block16_correct` | 16-lane binary32 comparison with two FMAs |
| `as_if_hypotf_lt_row` | `kernels/x86_64/hypot_lt.S` | 456 | `HypotLoop.row32_correct` | Unrolled loop for `n_blocks < 2⁴⁸`, with a log of ambiguous lanes |
| `as_if_hypot_lt_block8` | `kernels/x86_64/hypot_lt.S` | 126 | `HypotBlock.block8_correct` | 8-lane binary64 comparison with two FMAs |
| `as_if_hypotf_cr_block8` | `kernels/x86_64/hypot_cr.S` | 154 | `HypotCRBlock.cr_block8_correct` | 8-lane `hypotf` computed in binary64 and correctly rounded to binary32 |

See [distance comparisons](hypot.md) for the exact hypotheses.
