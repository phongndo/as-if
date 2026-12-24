# A64 as micro-operations, checked on Apple silicon

[AsIf/AArch64/Micro.lean](../AsIf/AArch64/Micro.lean) decodes the scalar A64 instructions that
Clang and the linker of Apple emit for `kernels/math64` and for the binary32 functions of
`kernels/x86_64/math_core_cr.h`. The result is a list of micro-operations of
[AsIf/Machine](../AsIf/Machine/Basic.lean). That list is the semantics of the instruction, so this
file is trusted. This page says what it assumes and how it was tested.

The [older model](../AsIf/AArch64/ISA.lean) serves the NEON leaves. The two share nothing.

## Assumptions

* **FPCR.** `mode` asks for 0 in RMode, FZ, FZ16, FIZ, AH, NEP and the trap enables. DN and AHP are
  free. FPCR is 0 when a program starts on macOS 27.2.1.
* **Pages.** ADRP is right only for a program at a multiple of 4096. Its first micro-operation is a
  guard on the address of the program, so a theorem about code with ADRP needs `Paged E`. The linked
  images have no ADRP, because the linker rewrites it.
* **SP.** An access with SP as its base faults unless SP is a multiple of 16.
* **X18.** macOS clears it at every trap. The harness sees 0 after each instruction, also after a
  write. So the model is wrong for a program that uses X18. `arm_micro.py compare` fails if an
  instruction of the image names it.
* **Memory.** Normal memory without alignment checks. The model does not ignore the top byte of a data
  address, as macOS does. It has a fault there, so this can only make a theorem weaker.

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

| Image | Instructions | Different | Refused |
|---|---|---|---|
| binary64 | 6998 | 0 | 4 |
| binary32 | 20784 | 0 | 4 |

These are the images whose disassemblies have the SHA-256 `74351eb7…` and `95360508…`. The refused
instructions are the four `brk #0` after the last function. This comparison does not see which
operation an instruction does. The hardware test does.

## Hardware

[arm_micro.c](../tests/isa/arm_micro.c) runs one instruction at a time. A signal handler returns into
a state with chosen values in all registers, and the trap after the instruction gives the state back.
So the test compares all of X0 to X30, SP, V0 to V31, NZCV, the program counter and 512 bytes of
memory, and not only the target. A fault must be a fault of the model.
[ArmMicro.lean](../tests/isa/ArmMicro.lean) replays the output with `fetch` and `Insn.exec`.

[apple-micro.vectors](../tests/isa/apple-micro.vectors) has 3943 vectors of 3037 different words. An
M5 Pro and an M4 Max give the same output for them. Its first lines record larger runs with the same
programs, whose output is not in the repository:

| Vectors for each CPU | M5 Pro | M4 Max | Different |
|---|---|---|---|
| Each word of both images, 10 inputs, with an earlier binary64 image | 110600 | 110600 | 0 |
| Each word of the binary64 image above, 10 inputs | 36600 | 36600 | 0 |
| Random fields in each encoding class | 38997 | 38983 | 0 |
| Words with one or two other bits, and random words | 82586 | 82587 | 0 |

The last row looks for masks that are too wide: whatever the decoder accepts must do what the
model says. `llvm-mc` calls none of the 82587 words of the M4 Max invalid.

This is a sample of the operands. The operands of floating-point instructions are chosen for hard cases:
cancellation, halves of a unit, products near the addend, subnormal results, limits of the integers,
and quiet and signaling NaNs. FPCR.DN is 0 or 1.

### NaN results

`Env.nan1`, `nan2` and `nan3` leave the bits of a NaN open. `nan1`, `nan2` and `nan3` in ArmMicro.lean
are the choice of these two CPUs. No vector contradicts it: 44 of the tracked ones and 3627 of the larger
runs have a NaN result. So the assumption about `Env` can be met.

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

## Planted defects

`arm_micro.py plant` changes one rule of the decoder at a time, one bit of a result, and one bit of an
instruction. The tracked vectors find all 48. At first they missed one: FNMUL must negate the product and
not an operand, which only the sign of a NaN shows. The vectors now have a class for FNMUL.

## Not tested

* Memory that a program may read but not write. The faults in the test are at the end of the memory
  and for a misaligned SP.
* X18, and the state that the model leaves out.
* Self-branches, which never trap. The generator leaves them out.
* Other CPUs, and sequences of instructions.

## Commands

    python3 -B tests/isa/arm_micro.py vectors -n 100 -s 1 library.dis > all.in
    lake env lean --run tests/isa/ArmMicro.lean filter all.in > kept.in
    clang -O1 -Wall -Wextra tests/isa/arm_micro.c -o build/arm_micro    # on a Mac
    build/arm_micro < kept.in > out.vectors                             # on a Mac
    lake env lean --run tests/isa/ArmMicro.lean check out.vectors

The last command also replays the tracked vectors, on any host. `arm_micro.py` describes the others.
