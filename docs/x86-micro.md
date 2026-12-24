# x86-64 decoder for the scalar math functions

[AsIf/X86/Micro.lean](../AsIf/X86/Micro.lean) translates x86-64 machine code to
the micro-operations of [AsIf/Machine/Basic.lean](../AsIf/Machine/Basic.lean).
It covers what Clang writes for `kernels/math64` and for the binary32 functions
in [math_core_cr.h](../kernels/x86_64/math_core_cr.h) with `-march=x86-64-v3`:
integer code, BMI, POPCNT, scalar and 128-bit VEX instructions, and [nine
forms](#sse2-without-vex) of SSE2 without VEX.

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
absolute addresses, SSE without VEX apart from the [nine
forms](#sse2-without-vex) below, EVEX, and ignored bits of an immediate. Many of
these are valid instructions that Clang does not write here. VPUNPCKLQDQ and
VUNPCKHPD are refused in every form, between registers too. So is INSERTPS
without VEX. VINSERTPS is refused from memory if bit 6 or 7 of the immediate is
1. No image in the table [below](#every-instruction-of-the-images) has one of
these four.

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
below differ, and 39 of the archive.

## Every instruction of the images

`x86_micro.py coverage` compares each instruction with `llvm-objdump`: length,
registers read and written, flags, immediates, addresses, size of each access,
and targets. Every byte of `.text` must be in one instruction.

| Image, SHA-256 | Instructions | Forms | Different | `int3` bytes, all refused |
|---|---|---|---|---|
| binary64, `9426fce4…` | 7393 | 263 | 0 | 1199 |
| binary32, `670da2e5…` | 17156 | 212 | 0 | 1032 |
| leaf functions, `494048d3…` | 76 | 37 | 0 | 30 |
| loops, `4264710b…` | 1163 | 122 | 0 | 101 |
| filter of SciPy, `944b19f8…` | 180 | 45 | 0 | 30 |
| quantization checks, `f8040c11…` | 39 | 27 | 0 | 35 |

These are the libraries that `tools/image64.py` builds, with the names `64`,
`32`, `leaf`, `loop`, `ndimage` and `quant`. The library `tile` has AVX-512
code, which this decoder refuses.

A form is a mnemonic with the kinds of its operands. As a control, each
instruction is also compared with the decoder's answer for the next one. 12 and
63 pass in the first two images, and 1 and 0 of these pairs are the same
instruction twice. In the other four none passes. The others agree in all that
is compared, since this comparison does not see which integer operation an
instruction does. The hardware test does.

### Bytes behind an instruction

In a record the bytes behind the instruction are always `int3`. A decoder that
reads one of them would pass there and could decode the images in another way.
`x86_micro.py tails` decodes each instruction of the images again with 256 other
endings of the window. The first byte behind the instruction takes every value,
and the others are mixed. The places and sizes are from
[image64.py](../tools/image64.py), and the library must be the one of the Lean
file.

| Image | Instructions | Endings | Another size or instruction |
|---|---|---|---|
| binary64 | 7393 | 1892608 | 0 |
| binary32 | 17156 | 4391936 | 0 |

A planted decoder refuses an instruction if the byte behind it is `48`. It is
found at each of the 7393 and 17156. This says nothing about encodings that are
not in these two images.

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
| All | 180452 | 12997 |
| Of the tests at the edges | 0 | 3347 |
| Different encodings | 47277 | 8391 |
| In the mode of the theorems | 175752 | 12759 |
| Mismatches among these | 0 | 0 |
| Faults that the model has too | 711 | 986 |
| Undefined flags, not compared | 17872 | 3221 |

The tests are every instruction of the binary64 and binary32 images, and of an
earlier build of the binary32 one, with 4 inputs, except direct jumps and calls
and `int3`. Then each form comes again, together with forms that the images do
not have, with 24 choices of random registers and 3 inputs for each. One choice
in three repeats a register. Direct jumps and calls have random distances of
both sizes. Each of the 809 rows of the opcode tables in the decoder has a
record in the archive.

Operands are random or chosen for hard cases: equal and nearly equal numbers in
comparisons, halves of a unit for rounding, sums that cancel in a fused
operation, infinities, subnormals, quiet and signaling NaNs, and misaligned
addresses for the instructions that need alignment.

Both have the same 907 forms, without the edges.

The last row does not count OF after SHLD and SHRD with a count above 1. It is
undefined, and nothing is compared there: in 41 of the first 5215 records, and
in 120 of the archive.

The first 5215 records of the archive are a selection by `x86_micro.py pick 3`:
3 records of each form with random registers, 1 for each immediate of a form
that has one, 24 for each conversion and rounding, the other modes for one form
in five, and 1 for each row of the opcode tables that has none by then. Except
in this last group, it leaves out the records of the instructions with the
registers of the images. All 5215 tests ran twice more on the same CPU and gave
the same lines.

### Edges

An audit found cases inside of the rules that no record of the full run reaches,
for example the carry out of ADC that comes only from the carry in. So 3347
records of the archive are for these. `x86_micro.py edges` writes their tests,
and all of them are kept:

- each condition of jcc, setcc and cmovcc with all values of the flags that it
  reads, and the other flags all 0 and all 1;
- additions, subtractions and comparisons on both sides of a carry and of an
  overflow, ADC and SBB with both values of CF, and results that are 0;
- INC, DEC and NEG of 0, 1, the limits and -1, and shifts by 1, by CL too;
- for binary32 and binary64: sums and fused sums that are exactly 0,
  `inf - inf`, `0 * inf`, `0 / 0`, ties, comparisons of equal numbers, of 0 and
  -0 and of NaNs, and conversions at the limits of the integers and halfway
  between two results.

Another audit changed 531 rules of the decoder, and the first 5215 records did
not notice 130 of them. The edges now have tests for these too: displacements of
4 bytes below 0, ADC and SBB where the operand and the carry in are 2^w
together, rsp as the operand of PUSH, POP and CALL, the last 8 bytes of a page
for loads of 16, two NaNs, and one rounding against two. With all 12997 records
and the current decoder, 528 of the 531 changes are noticed. The other three are
harmless. One says that OF is undefined after a shift by 1, which makes a
theorem weaker and not wrong. One converts an integer of 32 bits to binary32
through binary64, which is exact until the last rounding. And one reads bits 6
and 7 of the immediate of VINSERTPS from memory, which the decoder
[refuses](#what-is-refused). The rules of the audit are not in the repository.

They ran twice on the same CPU, on 2026-12-24, with the same output. The tests
at the edges came after the full run, so `x86_micro.py tests` now prints more
tests than the full run had.

### Changes in one place

`x86_micro.py changes` changes one thing in the micro-operations of an
instruction, as [for A64](arm-micro.md#changes-in-one-place), and counts the
changes that no record notices. A record notices a change if the result is
another one, and also if the changed instruction stops in the model where the
CPU went on, or goes on where the CPU had a fault. The count does not tell these
apart.

| Records | Shapes | Changes | Not noticed |
|---|---|---|---|
| The first 5215 | 827 | 46426 | 11672 |
| With the edges | 934 | 56538 | 12206 |
| The first 11129 | 934 | 56538 | 5336 |
| All 12997 | 963 | 58631 | 5457 |

`x86_micro.py hard 60` made 450060 tests for the instructions of the first 5215
records and the edges, half of them with operands that are equal or one step
from a carry, an overflow or a tie. They ran on the same CPU, and none differs
from the model. Their output is not in the repository. The archive has 1337 of
these records, which notice more, and 2284 with states that the solver z3 found.
z3 gave only these states: the results in the records are from the same CPU as
all others. The last 814 records are for [SSE2 without VEX](#sse2-without-vex).

z3 compared each of the 5457 with the right instruction, for all registers and
flags and for any memory, in which each byte may be readable or not, and
writable or not. It did so for the instructions of the shape that are in the
records:

- 5137 give the same result and the same fault.
- 10 change an operation on constants, and the result is the same constant.
- 13 show only if memory can be read but not written, or the other way, or if
  the image is at another address than in the test.
- For 297 z3 finds a difference that no record shows.

The 297 are:

- 129 change the address or the width of a load or a store. For 126 of them no
  result needs the part that changes, so only a fault can show it. Two take half
  of the address that CALL or RET loads, see below. One changes the address of a
  store.
- 80 leave out an undefined flag, which then keeps its value. In the records the
  CPU did not change it either.
- 76 are in POPCNT, SHLD, SHRD and XOR with an operand in memory, most of them
  in ZF for a result that is 0. For POPCNT, SHLD and SHRD the forms with
  registers notice such changes.
- 10 leave out the first step of VINSERTPS, which sets a temporary of the model
  to a constant. The temporaries start at 0 in the test.
- 2 change the last bit of the operand of VCVTTSD2SI to 32 bits. This changes no
  result: the last bit of a number below 2^52 does not decide between two
  integers. z3 calls them different, because it had the conversion as an unknown
  function. So at least 295 changes make a difference.

At least 37 changes make a difference in one of the images above that no record
shows, 26 of them only in an undefined flag. 36 of the 297 change the
micro-operations of an instruction in an image, by a computation over all their
instructions:

- 26 leave out an undefined flag, in DIV, BT, ANDN, BZHI, LZCNT, TZCNT and IMUL.
  The decoder leaves these flags open. So a theorem holds for each value of
  them, also for the old one.
- 7 change the second load of one VPUNPCKLDQ in the binary64 image. It loads 16
  bytes, and no result needs the last 8. The operand is a constant of the image.
  6 of them make a difference there. The other one takes OR for ADD in the
  address, and that is the same here, because the place of the constant is a
  multiple of 16. z3 saw a difference only for the operand in the record.
- 2 take half of the address that RET (587 places) or CALL through memory (4
  places) loads. This is a gap in the records. The decoder loads 64 bits. But in
  all records the upper 32 bits of the loaded address are 0, so they would not
  show a decoder that loads only 32. Six tests on 2026-12-24 with other
  addresses show that this CPU loads all 64 bits, and the model agrees. They are
  not in the archive yet.
- 1 is the last bit of the operand of VCVTTSD2SI (8 places), which changes no
  result.

3 more are among those that z3 calls equal. z3 judged a change only for the
instructions in the records, and not for every instruction of the images. A
shape leaves the constants out, so a change that is equal for the constants of
the records can differ for the constant of an image. An audit tried these
changes on the instructions of the images with 48 random states each:

- 2 are in OF of `cmp dword ptr [rsp+12], 0xf800001f` in the image of the loops.
  The records of this form have no constant below 0.
- 1 is in the lowest bit for `test dword ptr [rdi], 0x4000ffff` in the image of
  the quantization checks. In the records of this form the constant is even.

So 5137 holds for the instructions of the records only, and 295 and 37 are lower
bounds for the changes that make a difference.

19 shapes of the images have no record at all, so no number above counts them.
They have 97 of the 10338 instructions of the images with different
micro-operations. 16 of the 19 come first in the loops and 3 in the filter of
SciPy. All have an operand in memory. For 18 of them the operation and the form
of the address each have records, but not together. The last is CMP of an
operand in memory with a register of 64 bits. The full run did not start from
the instructions of these two images.

z3 5.4.1 ran on 2026-12-24. Its input, the numbers 36 and 19 and the run of the
audit were made with programs that are not in the repository, so no test repeats
them. Only one change is made at a time.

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

| MXCSR | | Full run, of 1175 | Archive |
|---|---|---|---|
| `3f80` | round down | 273 | 14 of 60 |
| `5f80` | round up | 278 | 19 of 60 |
| `7f80` | round to zero | 277 | 22 of 60 |
| `9fc0` | DAZ and FTZ | 47 | 3 of 58 |

## SSE2 without VEX

Code for every x86-64 CPU has SSE2 without VEX, for example [SciPy's
filter](machine-code.md#the-uniform-filter-of-scipy). The decoder has these
forms of it:

| Form | Operands |
|---|---|
| MOVUPD | a load and a store of 16 bytes |
| MOVAPD, XORPD, ADDPD, SUBPD, DIVPD, UNPCKLPD | two registers |
| CVTSI2SD | from a 64-bit register |

They keep the lanes 2 and 3 of the register, which VEX sets to zero. An operand
in memory must be aligned for all of them but MOVUPD, and the model has no such
fault, so the decoder refuses these operands. It also refuses `cvtsi2sd` from 32
bits, a prefix 66 behind REX, and REX.W where the instruction ignores it.

POPCNT is `popcount`, five steps with masks. `popcount_eval` in
[Popcount.lean](../AsIf/X86/Popcount.lean) proves for every word that they give
the number of bits 1.

814 tests are for these forms, on the Ryzen 9 9950X above, with equal output in
two runs. 772 are in the mode of the theorems, and none differs from the model.
They have NaNs in both operands, infinities and signed zeros, subnormal numbers,
a register as both operands, random lanes 2 and 3, and 14 accesses over the end
of a page, which are faults of the model too. 34 wrong rules, such as "CVTSI2SD
clears lane 1" or "POPCNT keeps CF", are all found.

The records do not notice every change of a rule. 175 of 2202 changes stay
unnoticed. 127 of them do not change the function, for example an arithmetic
shift where a mask removes the upper bits. The other 48 are in single address
forms: a POPCNT from memory reads a zero in 3 of 12 address forms only.

`llvm-mc` agrees with the decoder on 95064 encodings near these forms: it reads
the same instruction in all 6794 that the decoder accepts. This run and its
script are not in the repository.

## Planted defects

The archive finds each of these. The replay fails if one is missed. A change
counts as found if a record gets another result, and also if the model stops
where the CPU went on, or goes on where the CPU had a fault. The changes are
made in the decoded instruction, so none of them is found because the decoder
refuses it. 119 of the 123 are found by another result, 3 only because the model
stops, and 1, which leaves out the check of alignment, only because the model
goes on where the CPU had a fault.

- 123 changes of the semantics, for example `add` for `sub`, `mulhs` for
  `mulhu`, a flag that is not written, a wrong size, upper lanes that are kept,
  or no alignment check. Each is tried on the records that have it.
- One record with another bit in its output, another next address, another
  opcode byte (`vaddsd` to `vsubsd`), or another seed.

An earlier selection missed 6 of the first 70, among them floor for truncation
and the signed for the unsigned high product. The operands and the selection
were changed for these.

The next 17 came after the audit, and the others are for SSE2 without VEX and
POPCNT. The first 5215 records miss 10 of the 17, for example a carry out of ADC
that ignores CF, OF = 0 after INC, `x + -x = -0`, a tie that goes up in the
conversion of a 64-bit integer, and a displacement of 4 bytes without its sign.

One more was missed because of the replay and not of the records. The model
takes OF of SHLD and SHRD from an undefined value unless the count is 1, and the
replay used the OF of the CPU as this value. So a rule that did this for a count
of 1 too was not noticed. Now the undefined value is the opposite of the OF of
the CPU when the masked count is 0 or 1.

`X86Micro.lean drops` leaves out one micro-operation at a time. With up to 24
records of the full run for each form, 235 of 9297 are needed by no record. 92
write a register to itself and 86 are undefined flags. In 16 the value 0 goes to
a temporary register, 29 are loads of a lane that the result does not use, and 8
set PF just before it becomes undefined. The other 4 are alignment checks of
forms whose records are all aligned: other forms with the same check have
misaligned records.

## Limits

- The records are a sample of the operands. They prove nothing about the others.
- One CPU model. Another one can differ in NaN bits, which the model leaves
  open, and in undefined flags. No Intel CPU was run.
- The rules were not compared with the text of the manuals of Intel and AMD by a
  test. The audit read them without a copy of the manuals.
- A jump, call or return to an address that is not canonical is a fault of the
  CPU but not of the model. The archive has no such record. In a theorem the
  target is an address of the program or the return address.
- Other undefined flags get the value of the CPU. So the replay cannot see a
  rule that calls a defined flag undefined. That can only make a theorem weaker.
- One instruction at a time, so no sequences and no self-modifying code.
- The four other modes were tried. Unmasked exceptions, and DAZ or FTZ alone,
  were not. `mode` excludes them for caution.
- The harness is C and trusted: a wrong copy of a register that the CPU and the
  model both leave alone would not show.

## Commands

    # On any host, without the CPU: the archive, the planted defects, the opcode tables.
    python3 -BO tests/isa/x86_micro.py

    # What the archive does not notice.
    python3 -BO tests/isa/x86_micro.py changes tests/isa/zen5-micro.vectors

    # The bytes behind each instruction of the images that tools/image64.py built.
    python3 -BO tests/isa/x86_micro.py tails

    # Compare with llvm-objdump.
    python3 -BO tests/isa/x86_micro.py coverage build/math64_image/x86/libas_if_math64.so \
      build/math32_image/x86/libas_if_math32.so

    # On an x86-64-v3 CPU: run the tests of the archive again.
    clang -std=c11 -O2 -Wall -Wextra tests/isa/x86_micro.c -o build/x86-micro
    python3 -BO tests/isa/x86_micro.py --execute build/x86-micro
