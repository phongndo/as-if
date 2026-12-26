# A64 as micro-operations, checked on Apple silicon

[AsIf/AArch64/Micro.lean](../AsIf/AArch64/Micro.lean) decodes the scalar A64 instructions, and a few on
two doubles, that Clang and the linker of Apple emit for `kernels/math64` and for the binary32 functions
of `kernels/x86_64/math_core_cr.h`. The result is a list of micro-operations of
[AsIf/Machine](../AsIf/Machine/Basic.lean). That list is the semantics of the instruction, so this file is
trusted. This page says what it assumes and how it was tested.

The [NEON leaves](../AsIf/AArch64/ISA.lean) use a different decoder.
The tests here concern the instruction semantics used by the
[linked-image proofs](machine-code.md#what-has-to-be-read). Replaying
one instruction from a captured state tests neither the calling convention
nor the identity of the loaded library.

## Assumptions

* **FPCR.** `mode` asks for 0 in RMode, FZ, FZ16, FIZ, AH, NEP and the trap enables. DN and AHP are
  free. FPCR is 0 when a program starts on macOS 27.2.1.
* **Pages.** ADRP is right only for a program at a multiple of 4096. Its first micro-operation is a
  guard on the address of the program, so a theorem about code with ADRP needs that address. `Ready`
  in [Contract.lean](../AsIf/Machine/Contract.lean) has it for every function. The linked images have
  no ADRP, because the linker rewrites it.
* **SP.** An access with SP as its base faults unless SP is a multiple of 16.
* **X18.** macOS clears it at every trap. The harness sees 0 after each instruction, also after a
  write. So the model is wrong for a program that uses X18. `arm_micro.py compare` fails if an
  instruction of the image names it.
* **Memory.** Normal memory without alignment checks. The model does not ignore the top byte of a data
  address, as macOS does. It has a fault there, so this can only make a theorem weaker.

An instruction is a word at a multiple of 4: `decode` in [Micro.lean](../AsIf/AArch64/Micro.lean) reads
the bytes 0 to 3 of a window and none behind them.

Not modeled: FPSR, branch target identification, and everything that `AsIf/Machine/Basic.lean` lists.
Pointer authentication, all hints but NOP, traps and system instructions are refused.

Refused although they are near the subset: conversions to unsigned integers, SDIV, REV, CLS, minimum
and maximum, FRINTA, half precision, and exclusive or ordered accesses. The images have none of them.

## What Lean proves

For all operands, the flags of the rules are those of `AddWithCarry` in the manual: `sub_flags_x`,
`sub_flags_w`, `add_flags_x` and `add_flags_w`. They are needed because a subtraction sets Z and C by
comparisons. `page_image` is the arithmetic of ADRP. Examples pin the micro-operations of
eight instructions, and 21 words that the decoder refuses.

## Every instruction of the images

`arm_micro.py compare` reads the disassembly of `llvm-objdump` and compares each instruction with the
decoded one: the registers written and read, the flags that a condition reads, immediates, the size
of each access, and targets.

| Image, SHA-256 of the disassembly | Instructions | Different | Refused |
|---|---|---|---|
| binary64, `74351eb7…` | 6998 | 0 | 4 |
| binary32, `2be2f694…` | 20491 | 0 | 4 |
| leaf functions, `762242b0…` | 82 | 0 | 4 |
| loops, `58f79eac…` | 1083 | 0 | 4 |
| filter of SciPy, `319253d5…` | 135 | 1 | 4 |
| quantization checks, `f0e59bd8…` | 46 | 0 | 4 |

These are the libraries that `tools/image64.py` builds, with the names `64`, `32`, `leaf`, `loop`,
`ndimage` and `quant`. The library `tile` is for x86-64 only. The refused instructions are the four
`brk #0` after the last function of each image. The one difference is an error of the comparison: it
expects that `dup v0.2d, v0.d[0]` reads both halves of `v0`. The instruction reads one half, and so does
the model. This comparison does not see which operation an instruction does. The hardware test does.

## Hardware

[arm_micro.c](../tests/isa/arm_micro.c) runs one instruction at a time. A signal handler returns into
a state with chosen values in all registers, and the trap after the instruction gives the state back.
So the test compares all of X0 to X30, SP, V0 to V31, NZCV, the program counter and 512 bytes of
memory, and not only the target. A fault must be a fault of the model.
[ArmMicro.lean](../tests/isa/ArmMicro.lean) replays the output with `fetch` and `Insn.exec`.

[apple-micro.vectors](../tests/isa/apple-micro.vectors) has 11144 vectors of 8851 different words:

| Vectors | Operands | CPU |
|---|---|---|
| 3943 | random, and random fields of the word | M5 Pro and M4 Max, the same output |
| 1193 | [hard ones](#changes-in-one-place) | M5 Pro and M4 Max, the same output |
| 2797 | [division by zero, carries, and more cases](#cases-of-the-rules) | M5 Pro and M4 Max, the same output |
| 480 | [two doubles at once](#two-doubles-at-once) | M5 Pro and M4 Max, the same output |
| 2516 | [products and sums of two doubles](#two-doubles-at-once) | M5 Pro and M4 Max, the same output |
| 185 | [forms of the images](#changes-in-one-place) that had no vector | M5 Pro and M4 Max, the same output |
| 30 | [words of the images](#changes-in-one-place) | M5 Pro and M4 Max, the same output |

On 2026-12-24 all 11144 ran twice on the M4 Max. The output is the same as on the M5 Pro, so two kinds
of Apple processor agree on them. `make arm-micro` compares the number of vectors with the line
`# vectors:` in the file (`check`) and the SHA-256 of the file with the one in
[arm_micro.py](../tests/isa/arm_micro.py) (`plant`). So a deleted vector is found.
That [target](../kernels/targets.mk) replays saved vectors in Lean and
tests the checker. It does not run new instructions on either Mac.

| Vectors | Who chose the inputs |
|---|---|
| 3943 | random numbers of `vectors` |
| 1113 | random numbers at the edges, from `hard`, selected by `changes` |
| 53 | states that z3 found |
| 27 | states that an audit found |
| 2797 | `edges` and `cases`, written by the author of the tests after two audits |
| 480 | `pairs`, written together with the rules for two doubles |
| 2516 | `fused` and `beside`, written by the author of these rules |
| 185 | random numbers of `shapes`, selected by `changes` |
| 30 | random numbers of `words` and `hard` for words of the images, selected by `changes` |

The auditor wrote neither the decoder nor the tests.

The first lines of the file record larger runs with the same programs, whose output is not in the
repository:

| Vectors for each CPU | M5 Pro | M4 Max | Different |
|---|---|---|---|
| Each word of earlier builds of the binary64 and binary32 images, 10 inputs | 110600 | 110600 | 0 |
| Each word of the binary64 image above, 10 inputs | 36600 | 36600 | 0 |
| Each word of the six images above, 10 inputs, and 300 more for 155 of them | 165330 | 165330 | 0 |
| Random fields in each encoding class | 38997 | 38983 | 0 |
| Words with one or two other bits, and random words | 82586 | 82587 | 0 |
| Each word of the vectors, 120 hard inputs | 365880 | 365880 | 0 |

The row with one or two other bits looks for masks that are too wide: whatever the decoder accepts must
do what the model says. `llvm-mc` calls none of the 82587 words of the M4 Max invalid.

This is a sample of the operands. The operands of floating-point instructions are chosen for hard cases:
cancellation, halves of a unit, products near the addend, subnormal results, limits of the integers,
and quiet and signaling NaNs. FPCR.DN is 0 or 1.

### NaN results

`Env.nan1`, `nan2` and `nan3` leave the bits of a NaN open. `nan1`, `nan2` and `nan3` in ArmMicro.lean
are the choice of these two CPUs. No vector contradicts it. 1361 of the 11144 vectors, and 41 of the
first 3943, have a NaN result whose bits `Env` leaves open. So the assumption about `Env` can be met.

* With DN = 0 the result is the first signaling NaN among the operands, else the first quiet one, made
  quiet. FMADD and its variants look at the addend first. An invalid operation without a NaN gives
  `7ff8000000000000` or `7fc00000`, and so does infinity times zero plus a quiet NaN.
* With DN = 1 it is always that default NaN.
* The negated operands of FMSUB, FNMADD and FNMSUB have their sign changed before this rule, and FNMUL
  and FABD change the sign of the NaN after it.

### Other modes

With RMode 1, 2 or 3, FZ, AH, FIZ or NEP, both CPUs give results that differ from the model, so `mode`
needs each of these. The [first lines](../tests/isa/apple-micro.vectors) have the counts. The trap
enables and FZ16 were not tested. They are in `mode` for caution.

### Two doubles at once

Without a flag for the CPU, Clang makes NEON code for the filters of SciPy. The decoder has these forms
for it: FADD, FSUB and FDIV of `v.2d`, and DUP of one half of a register. The operation on each half is
the scalar one. No other arrangement is accepted for them.

480 tests are for these forms: 280 of FADD and FSUB, 140 of FDIV and 60 of DUP, with NaNs in both
operands, infinities, signed zeros, subnormal numbers and the same register twice. The M4 Max gives the
same output in two runs, and the M5 Pro the same results. No test differs from the model. All ten wrong
rules for these forms are found, such as a half from the wrong operand or FSUB as FADD, and so are a
changed result and a changed instruction.

Four more forms are for the loop of `gaussian_filter` in SciPy, where Clang fuses the sums: FMLA of
`v.2d` with a vector and with one half of a register, FMUL with one half of a register, and LD1R of a
double with a base that moves by 8. The half is read before the result is written, because both can be
the same register.

2428 tests are for these forms, with the same output in two runs on both CPUs. None of them differs from
the model. The factors and addends have signed zeros, infinities, subnormal numbers, NaNs in each place,
ties to an even number above and below, and sums where one rounding and two give different numbers. Each
value of each register field occurs, both halves of the element, and one register for two or three
operands. LD1R has every distance from a multiple of 8, a stack pointer that is no multiple of 16, and
29 faults. After a fault neither the vector nor the model has registers, so no vector shows that a fault
leaves the base alone.

All 43 wrong rules for these forms are found. 42 give another result, such as two roundings for one, the
other half, a half that is read after the write, or a base that does not move. One leaves out the check
of SP in LD1R. It is found because the model goes on where the CPU has a fault. Of 2036 tests with words
that differ from the new forms in one or two bits outside of the register fields the decoder takes 88,
and the CPU does the same as the model for them.

## Planted defects

`arm_micro.py plant` changes one rule of the decoder at a time, one bit of a result, and one bit of an
instruction. The tracked vectors find all 115. A changed rule counts as found if a vector gets another
result, and also if the model stops there or the decoder refuses the instruction. 3 of the 115 change a
vector and not a rule. Of the other 112 rules 110 are found by another result, and two, which leave out
a check of SP, because the model goes on where the CPU has a fault. At first the vectors missed one:
FNMUL must negate the product and not an operand, which only the sign of a NaN shows. The vectors now
have a class for FNMUL.

An audit then found wrong rules that the first 3943 vectors do not see. 13 of the planted ones are of
this kind. Two are UDIV by zero and SMULH, which had no vector. In the others a flag is wrong only for
some operands and some forms: the carry of ADCS from the carry in, the carry of CMP for equal operands,
the overflow of CMP, CMN, CCMP and CCMN, FCCMP of 0 and -0, and CSINC of `ffffffff`.

### Cases of the rules

A case is a class of instructions with one value of the bits that select something in its rule: the size,
the addressing form, the kind of shift, the condition. `arm_micro.py cases -n 8` makes 8 random words for
each value, and the decoder accepts words of 742 cases. The first 3943 vectors had no word for 246 of
them, mostly loads and stores of some sizes with an addressing form, and SMULH. Now each of them has one.
A case that the decoder accepts for few words only can still be absent from this count.

A case with a vector can still miss a wrong rule. An audit changed 414 rules, and the first 3943 vectors
did not notice 57 of them: UDIV by zero that gives all ones, or FABS that keeps the sign of -0.
`arm_micro.py edges` has 2633 tests for what they need: zeros of both signs, NaNs in each operand, ties
and limits of the conversions, one rounding against two, bit fields with the sign in their last bit,
offsets below zero in a W register, SP that is no multiple of 16, and carries that come only from the
carry in. Now the vectors notice all 414. The rules of the audit are not in the repository.

### Changes in one place

`ArmMicro.lean changes` tests the vectors in a finer way. It takes the micro-operations of an
instruction and changes one thing: an operation for a similar one, a register, a number by one, or a
micro-operation that is left out. A vector notices the change if the result differs from that of the
CPU, and also if the changed instruction stops in the model where the CPU went on, or goes on where the
CPU had a fault. The count does not tell these apart. Instructions whose micro-operations differ only in
the numbers of registers and in constants have one shape, and a change counts as noticed if a vector of
the shape notices it.

| Vectors | Shapes | Changes | Not noticed |
|---|---|---|---|
| The first 3943 | 752 | 34242 | 15882 |
| The first 5136 | 752 | 34242 | 5697 |
| The first 7933 | 952 | 39418 | 7123 |
| The first 8413 | 955 | 39473 | 7123 |
| All 11144 | 1004 | 41146 | 7230 |

`arm_micro.py hard -n 120 -s 5` made 120 tests for each word of the vectors: operands that are equal,
opposite, or one step from a carry or an overflow, conditions that hold, SP that is no multiple of 16,
and one register as base and index. `changes` kept the 1113 that notice more. Then the solver z3 looked
for states that show a difference in what was left, which gave 53 vectors. The audit counts such changes
in another way, and 27 vectors are states that it found. The 2797 vectors that follow and the 480 after
them were not chosen for this count. They bring new shapes. Of what they leave open, only the part in
the images was sorted, see below.

z3 compared each of the 5697 with the right instruction, for every word of its shape among the first 5136
vectors:

- 5687 give the same result for all registers, flags and memory. Most of them change a sign or zero
  extension of a number that already fits, or an operation on constants.
- 6 are in the guard of ADRP. They show only in a program that is not at a multiple of 4096.
- 4 leave out a rounding toward zero before FCVTZS, which rounds toward zero itself. Here z3 calls them
  different, because it had the rounding operations as unknown functions.

948 of the 7123 are in an instruction of one of the images above, by a computation over all their
instructions. z3 judged these 948 too, for every word of their shape among the first 8413 vectors:

- 933 give the same result.
- 12 make a difference that none of these vectors shows. 5 take OR for ADD in the address of LDP or STP.
  4 are in the check that SP is a multiple of 16, for a store of 8 bytes. 3 change how ADD of W
  registers with a shifted operand extends a number.
- 3 are again the rounding before FCVTZS, which changes no result.

These were two runs of z3 5.4.1 on 2026-12-24. Their input and the number 948 were made with programs
that are not in the repository, so no test repeats them. Only one change is made at a time. A change is
judged for the words among these vectors, and not for each word of the images. A shape leaves the
constants out, so a change that is equal for the constants of the vectors can differ for the constant of
an image. So 5687 holds for these words only, and at least 6 of the 5697 make a difference.

42 shapes of the images had no vector among the first 8413, so no number for them counts these. They
have 180 of the 11422 different instructions of the images. Among them are LDR and STR of S registers
without an offset, LDP and STP of S registers at SP, MUL of W registers, AND of two X registers, and
CSEL, CSINC and CCMP of W registers under some conditions. `arm_micro.py shapes -n 30 -s 91` writes 240
tests of each, with other registers. They ran twice on both CPUs with the same output, and none differs
from the model. The archive has 185 of them, those that notice more. Now each shape of the images has a
vector. The number of shapes of the images was counted with a program that is not in the repository.

`arm_micro.py words -n 10 -s 101` writes 10 random tests for each word of the six images, except
self-branches. With them ran 300 tests at the edges for each of 155 words, for which z3 had found a
difference that no vector shows, or had no answer. So the constants of these words are those of the
images. No result differs from the model, which refuses only `brk #0`. The archive has 30 of these
tests, those that notice more.

Of the 7230 changes that are left 1049 are in an instruction of one of the images. z3 judged them once
more, now for every instruction of the images with its own constants, which gave 32092 questions:

- 1046 give the same result and the same fault. For one of them, OR for ADD in the address of the second
  register of STP, z3 had no answer in 2 seconds in one place. There a small question gave it: the
  address is a multiple of 16.
- 3 leave out the rounding before FCVTZS, which changes no result.

So each change of this kind in an instruction of the images changes nothing or is noticed by a vector.
This does not hold for two changes at once, and the programs of this run are not in the repository
either.

## Not tested

* Memory that a program may read but not write. The faults in the test are at the end of the memory and
  for a misaligned SP.
* X18, and the state that the model leaves out.
* Self-branches, which never trap. The generator leaves them out.
* Other CPUs, and sequences of instructions.
* The text of the manual. The rules cite its sections, but no test compares them with it.

## Commands

    python3 -B tests/isa/arm_micro.py vectors -n 100 -s 1 library.dis > all.in
    lake env lean --run tests/isa/ArmMicro.lean filter all.in > kept.in
    clang -O1 -Wall -Wextra tests/isa/arm_micro.c -o build/arm_micro    # on a Mac
    build/arm_micro < kept.in > out.vectors                             # on a Mac
    lake env lean --run tests/isa/ArmMicro.lean check out.vectors

    # The tests with hard operands, and the vectors of them that notice more changes.
    python3 -B tests/isa/arm_micro.py hard -n 120 -s 5 out.vectors > hard.in
    build/arm_micro < hard.in > hard.vectors                            # on a Mac
    lake env lean --run tests/isa/ArmMicro.lean changes out.vectors hard.vectors

    # The vectors of the last two parts.
    python3 -B tests/isa/arm_micro.py fused -n 60 -s 71 out.vectors > fused.in
    python3 -B tests/isa/arm_micro.py beside -s 72 out.vectors > beside.in
    python3 -B tests/isa/arm_micro.py shapes -n 30 -s 91 out.vectors > shapes.in

`check` also replays the tracked vectors, on any host. `arm_micro.py` describes the others.
