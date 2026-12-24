# x86-64 decoder for the scalar math functions

[AsIf/X86/Micro.lean](../AsIf/X86/Micro.lean) translates x86-64 machine code to
the micro-operations of [AsIf/Machine/Basic.lean](../AsIf/Machine/Basic.lean).
It covers what Clang writes for `kernels/math64` and for the binary32 functions
in [math_core_cr.h](../kernels/x86_64/math_core_cr.h) with `-march=x86-64-v3`:
integer code, BMI, and scalar and 128-bit VEX instructions.

The translation is the semantics of the instruction, so the decoder is trusted.
This page says what was compared with what. The [AVX-512 model](x86-isa.md) is
separate and older.

## State

[MicroRegs.lean](../AsIf/X86/MicroRegs.lean) numbers the registers.

| Numbers | Contents |
|---|---|
| 0 to 15 | general registers in the order of ModR/M |
| 16 to 79 | `16 + 4*i + j` is the 64-bit lane `j` of `ymm i` |
| 80 to 84 | CF, ZF, SF, OF, PF |
| 112 to 119 | temporaries of one instruction |

`mode` is the assumption about MXCSR: round to nearest even, no DAZ, no FTZ, and
all exceptions masked. The sticky bits are free.

## What is refused

`decode` gives `none` for every encoding that is not in its tables. The theorem
`refuses` in [the test](../tests/isa/X86Micro.lean) lists 50 examples: LOCK,
segment and address-size prefixes, 16-bit operands, `ah`, REX and VEX fields
that the instruction ignores, `VEX.L = 1`, a `VEX.vvvv` that must be 1111,
absolute addresses, SSE without VEX, EVEX, and ignored bits of an immediate.
Many of these are valid instructions that Clang does not write here.

## What is not modeled

- AF, the sticky flags of MXCSR, and `#AC`.
- Timing, interrupts, and other threads.
- A 16-byte access is two accesses of 8 bytes.
- An undefined flag is any word (`Micro.junk`).
- The bits of a NaN result are open in `Env`, for each step of the program.

The last point needs the step. For a NaN operand, x86 returns that operand with
its own sign, also where the instruction negates it. The decoder writes
`vfnmadd` as `dfma (dneg a) b c`. The records at the start of
[the archive](../tests/isa/zen5-micro.vectors) show the effect on a Ryzen 9
9950X, with `b = 1.0` and `c = 2.0`:

| Instruction | `a` | Operands of `dfma` | Result |
|---|---|---|---|
| `vfnmadd` | `7ff8000000000001` | `fff8000000000001`, `b`, `c` | `7ff8000000000001` |
| `vfmadd` | `fff8000000000001` | `fff8000000000001`, `b`, `c` | `fff8000000000001` |

So the two operations get the same operands in the model and give different
bits. No function of the operation and its operands describes this CPU. A
function that also gets the step does: the replay uses one, and with it no
record has another NaN. If it ignores the negation, 298 records of the full run
below differ, and 12 of the archive.

## Every instruction of the images

`x86_micro.py coverage` compares each instruction with `llvm-objdump`: length,
registers read and written, flags, immediates, addresses, size of each access,
and targets. Every byte of `.text` must be in one instruction.

| Image, SHA-256 | Instructions | Forms | Different | `int3` bytes, all refused |
|---|---|---|---|---|
| binary64, `9426fce4…` | 7393 | 263 | 0 | 1199 |
| binary32, `670da2e5…` | 17156 | 212 | 0 | 1032 |

A form is a mnemonic with the kinds of its operands. As a control, each
instruction is also compared with the decoder's answer for the next one. 12 and
63 pass, and 1 and 0 of these pairs are the same instruction twice. The others
agree in all that is compared, since this comparison does not see which integer
operation an instruction does. The hardware test does.

## Hardware

[x86_micro.c](../tests/isa/x86_micro.c) runs one instruction at a time. A signal
handler returns into a chosen state, and the trap after the instruction gives
the state back. So the test compares every register in the table above, the
address of the next instruction and 512 bytes of memory, and not only the
target. A fault must be a fault of the model.
[X86Micro.lean](../tests/isa/X86Micro.lean) replays the output with the decoder
and `Insn.exec`.

The full run was on 2026-12-24 on a Ryzen 9 9950X (Zen 5, microcode `b404035`,
Linux 6.18.67). Its output has the SHA-256 `e3dba05b…` and is not in the
repository.

| Records | Full run | Archive |
|---|---|---|
| All | 180452 | 5215 |
| Forms | 907 | 907 |
| Different encodings | 47277 | 4466 |
| In the mode of the theorems | 175752 | 5019 |
| Mismatches among these | 0 | 0 |
| Faults that the model has too | 711 | 31 |
| Undefined flags, not compared | 17872 | 356 |

The tests are every instruction of both images, and of an earlier build of the
binary32 one, with 4 inputs, except direct jumps and calls and `int3`. Then each
form comes again, together with forms that the images do not have, with 24
choices of random registers and 3 inputs for each. One choice in three repeats a
register. Direct jumps and calls have random distances of both sizes. Each of
the 795 rows of the opcode tables in the decoder has a record, in the archive
too.

Operands are random or chosen for hard cases: equal and nearly equal numbers in
comparisons, halves of a unit for rounding, sums that cancel in a fused
operation, infinities, subnormals, quiet and signaling NaNs, and misaligned
addresses for the instructions that need alignment.

The archive is a selection by `x86_micro.py pick 3`: 3 records of each form with
random registers, 1 for each immediate of a form that has one, 24 for each
conversion and rounding, the other modes for one form in five, and 1 for each
row of the opcode tables that has none by then. Except in this last group, it
leaves out the records of the instructions with the registers of the images.
5189 of its 5215 tests ran once more on the same CPU and gave the same lines.

### Seven false alarms

A first run had 7 mismatches among 176268 records. All were faults of the
harness, not of the model or the CPU. The code page was writable while an
instruction ran, so three `call rsp` could push into it. And in four records a
jump to a page without code was counted as a fault of the jump, but it is the
fetch after it that faults. Now the page is read-only while the instruction
runs, and a fault at another address than that of the instruction counts as a
jump that succeeded. The full run above is with this harness.

### Other modes

With another rounding mode or flushing, results differ from the model, so `mode`
is needed.

| MXCSR | | Full run, of 1175 | Archive, of 49 |
|---|---|---|---|
| `3f80` | round down | 273 | 10 |
| `5f80` | round up | 278 | 11 |
| `7f80` | round to zero | 277 | 14 |
| `9fc0` | DAZ and FTZ | 47 | 1 |

## Planted defects

The archive finds each of these. The replay fails if one is missed.

- 70 changes of the semantics, for example `add` for `sub`, `mulhs` for `mulhu`,
  a flag that is not written, a wrong size, upper lanes that are kept, or no
  alignment check. Each is tried on the records that have it.
- One record with another bit in its output, another next address, another opcode
  byte (`vaddsd` to `vsubsd`), or another seed.

An earlier selection missed 6 of the 70, among them floor for truncation and the
signed for the unsigned high product. The operands and the selection were changed
for these.

`X86Micro.lean drops` leaves out one micro-operation at a time. With up to 24
records of the full run for each form, 235 of 9297 are needed by no record. 92
write a register to itself and 86 are undefined flags. In 16 the value 0 goes to
a temporary register, 29 are loads of a lane that the result does not use, and 8
set PF just before it becomes undefined. The other 4 are alignment checks of
forms whose records are all aligned: other forms with the same check have
misaligned records.

## Limits

- The records are a sample of the operands. They prove nothing about the others.
- One CPU model. Another one can differ in NaN bits, which the model leaves open,
  and in undefined flags.
- One instruction at a time, so no sequences and no self-modifying code.
- The four other modes were tried. Unmasked exceptions, and DAZ or FTZ alone,
  were not. `mode` excludes them for caution.
- The harness is C and trusted: a wrong copy of a register that the CPU and the
  model both leave alone would not show.

## Commands

    # On any host, without the CPU: the archive, the planted defects, the opcode tables.
    python3 -BO tests/isa/x86_micro.py

    # Compare with llvm-objdump.
    python3 -BO tests/isa/x86_micro.py coverage build/math64_image/x86/libas_if_math64.so \
      build/math32_image/x86/libas_if_math32.so

    # On an x86-64-v3 CPU: run the tests of the archive again.
    clang -std=c11 -O2 -Wall -Wextra tests/isa/x86_micro.c -o build/x86-micro
    python3 -BO tests/isa/x86_micro.py --execute build/x86-micro
