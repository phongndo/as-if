# Machine code of the math functions

Theorems on the bytes of compiled functions, for x86-64 Linux and AArch64 macOS.
The first section is about the engine that all of these proofs share.

## Engine

A proof starts from the bytes in [X86/Image64.lean](../AsIf/X86/Image64.lean) and
[AArch64/Image64.lean](../AsIf/AArch64/Image64.lean). A decoder turns them into
micro-operations of a small machine. A symbolic executor runs these and writes a
straight program of definitions, tests and conditions. The kernel evaluates the
executor. A person or a tactic proves the conditions and the results.

### What has to be read

A theorem is about the real function only if these files are right. Nothing
proves them.

| File | Contents | Evidence |
|---|---|---|
| [Word.lean](../AsIf/Machine/Word.lean) | The operations on 64-bit words | Definitions; the decoder tests run them |
| [Basic.lean](../AsIf/Machine/Basic.lean) | State, micro-operations, one step, `Reach` | The same |
| [X86/Micro.lean](../AsIf/X86/Micro.lean) | The x86-64 decoder | [Tests](x86-micro.md) |
| [AArch64/Micro.lean](../AsIf/AArch64/Micro.lean) | The AArch64 decoder | [Tests on two CPUs](arm-micro.md) |
| The image files | The bytes of the library | Generated from the linked library |
| [Contract.lean](../AsIf/Machine/Contract.lean), [Transforms.lean](../AsIf/Machine/Transforms.lean) | `Implements`, `Transforms` | Definitions |
| [Library.lean](../AsIf/Machine/Library.lean) | What `calloc`, `free` and `abort` do | Assumed |

The tests are samples of the operands. The Lean kernel is trusted too.

### What `Implements` says

`Implements A P E Ab entry c pre f` is about every state `s` at the offset `entry`
whose argument registers hold values with `pre`. The caller must meet `Ready`:

- the bytes of the program are in memory, readable and not writable;
- MXCSR or FPCR has the bits that `mode` asks for: round to nearest, keep
  subnormal numbers, no traps;
- the stack pointer has its alignment, and `c.frame` bytes below it are writable;
- the program begins at a multiple of 4096 and ends at most at 2^47;
- the return address is below 2^47, and on AArch64 a multiple of 4.

The bounds on addresses are conditions of the theorems and no claim about a processor or a
system. For a program or a return address outside of them the theorems say nothing.

Then the execution reaches, without a fault and after finitely many steps, a
state with `Ab`, or the return of the function. At the return:

- the results are `f`, up to the bits of a NaN where the contract says so;
- the stack pointer and the registers in `c.keep` are back;
- readable memory outside the `c.frame` bytes has not changed.

`Ab` stands for `abort`. A theorem for every `Ab` says that the function returns.
`Transforms` says the same of a function with arrays or `calloc`: it makes the
results and a new heap, and does not change the rest of the memory.
`exists_ready` in [Example.lean](../AsIf/Machine/Example.lean) constructs a state
with `Ready`, so the hypothesis can be met.

### `Fn₀` and `Fn`

[Link.lean](../AsIf/Machine/Link.lean) has two forms of this for the library.

- `X64.Fn₀ E Ab c` needs only the code and the constants of the image. The functions
  that never call the C library have this form, such as `cbrt`, `rsqrt` and `hypot`.
- `X64.Fn E Ab c` is for the others, such as `sin`. The program also has three slots
  with the addresses of `calloc`, `free` and `abort`, which the loader fills. The
  theorem holds for all addresses where the functions keep `Library`:
  `calloc` returns 0 or a new block of zeros, `free` takes a block back, both
  return and use at most 65536 bytes of the stack, and a state at the address of
  `abort` has `Ab`. The processor can go to the three addresses: they are below 2^47,
  and on AArch64 multiples of 4. If `calloc` returns 0, the program calls `abort`. So `sin`
  returns the right result, or the program has called `abort`.

`Fn₀` implies `Fn`. `X64.fn_runs` and `A64.fn_runs` in
[Example.lean](../AsIf/Machine/Example.lean) give a state and a C library that meet all
hypotheses of such a theorem at once. [Runs.lean](../AsIf/Machine/Runs.lean) applies them
to all 38 public functions, on both machines, and also gives arguments with the
precondition. For 13 functions it takes `Places`, which
[Places.lean](../real/AsIfReal/Machine/Places.lean) proves.

### What is proved

The executor and everything after it is not trusted.

- `run_sound` in [Run.lean](../AsIf/Machine/Sound/Run.lean): if the conditions of
  the program of `run` hold, every execution follows it to one of its ends.
- `implements` in [Function.lean](../AsIf/Machine/Sound/Function.lean): the
  kernel checks that each end is a return with the stack, the kept registers and
  the memory as above. If the conditions hold and the results are right, the
  function meets `Implements`. A call uses the `Implements` of the callee.
- `implements_cut` in [Segment.lean](../AsIf/Machine/Segment.lean): the same for
  loops, with an invariant at each head and a measure that gets smaller. A head
  lists the registers and stack slots that change in the loop. A slot has 8 bytes,
  or 4 bytes for a word of at most 32 bits or a value of which only the low half is
  known.

Where the executor cannot go on, its program ends in `.fail`, and the condition of
that end is `False`. So a proof has to show that no input gets there.

The tactics in [Lift.lean](../AsIf/Machine/Lift.lean) and
[Goal.lean](../AsIf/Machine/Goal.lean) only build terms that the kernel checks.
The normal form of binary64 terms in [Float.lean](../AsIf/Machine/Float.lean) orders the
operands by hash codes that depend on internal names, so a proof that somebody edits can
get other goals and need another try. A proof that is checked as it is does not change.

[defects.py](../tests/machine/defects.py) plants 84 wrong rules in the executor and
the contract check, one at a time, and requires a proof to fail for each one. A proof
that stops at a limit of Lean does not count as failed, and for seven of the rules the
proof only names something that is gone with the change, which shows less. The script does
not test the files in the table. A wrong `mode` in `X64.cfg` or `A64.cfg` breaks no
proof: only its definition, the examples beside it and a reader guard it.

If the executor stops, `lift_program` and `short_program` say at which instruction and why. This message
comes from a second copy of the executor in Lift.lean, `Diag.run`, which no proof uses.
[stops.py](../tests/machine/stops.py) runs both copies on ten small functions that need its cases,
and requires the same ends and the right place in the message. Then it takes five cases out of the
second copy, one at a time, and requires that the function for that case fails.
`stops.py --library`, which is run by hand, compares the two for the programs of `lift_program`,
`short_program` and `ptx_lift` in the library, each with three amounts of fuel: its own, 7 and 60. A
run on 24 December 2026 made 1830 comparisons and found no difference. It does not compare the
functions with `lift_loops`.

### Limits

- Not modeled: timing, interrupts, sticky exception flags, writes of other threads.
- The library is compiled with `-fno-math-errno`. The theorems give no
  guarantee about `errno` across calls to the system library.
- A signaling NaN counts as a NaN. If the result is a NaN, its sign, its payload and
  whether it is quiet are left open.
- `Library` is an assumption about the C library. Nothing tests it. "Readable" and
  "writable" mean the bytes that belong to the program there, not all that a page table
  allows: the C library may write its own data, such as `errno` or the size in front of
  a block. A caller that counts `errno` to its memory does not get it back unchanged.
- A function that calls the C library needs more than 65536 free bytes of stack, for
  `calloc` and `free`. On a smaller one, such as the stack of a signal handler, its
  theorem says nothing.
- Two faults are not in the model: a jump on x86-64 to an address that is not canonical,
  and a program counter on AArch64 that is no multiple of 4. The conditions on addresses
  in `Ready` exclude them for the program and for the return, and those in `Library`
  for `calloc`, `free` and `abort`. No proof draws a conclusion from the condition on the
  return address or from the three in `Library`, so no planted defect tests them.
- The contract on AArch64 does not say that `x18` is kept, which macOS reserves.
- The memory below the stack pointer may keep values of the function.

### Changed bytes

[bytes.py](../tests/machine/bytes.py) changes one byte of a frozen image and requires
the theorem about the function to fail. It compiles all modules between the image and
the theorem again. Each change ends with one of these words:

- **found**: the module read the new byte, and the kernel does not have the whole proof.
- **refused**: the executor stops in the changed code, for example because the decoder
  has no rule for the new instruction. The theorem fails here too, but only because this
  code is outside of what the executor knows. That says less than *found*.
- **LIMIT** or **UNKNOWN**: Lean or the executor gave up at a limit of steps, depth,
  memory or the size of a number, or the test did not run. Nothing is known.
- **equal**: the theorem still passes, and the changed code computes the same. This
  needs the same instructions from LLVM, or a reason in the script that a person has
  found.

A change after which the theorem passes for any other reason ends the test with an
error. The script knows a limit by its message. At each start it tests this with a few
made-up proofs. A limit that Lean does not report, such as the depth of `simp` for side
conditions, counts as a failed proof, so a *found* can hide such a limit. Three kinds of
cases have to come out the other way. With no change, with a byte of a function that the
proofs do not name and with a byte of such a table, the theorem has to pass. And a byte
that gives no instruction for the decoder has to be refused.

[ptx.py](../tests/machine/ptx.py), the same kind of test for PTX, takes the limits from
this script and also counts *refused* apart. There it does not say why the executor stops,
and a path that does not end is *refused* too.

Both drivers can try a different edit after a recognized Lean limit or
an executor refusal. The original edit stays inconclusive and counts
separately. A process timeout, a missing file or an unobserved edit
ends the case as unknown even when another edit would have worked.
[Regression tests](../benchmarks/test_machine_attempts.py) force those
failures before an otherwise successful second edit.

`make machine-bytes` takes a few bytes of each of these functions:

| | x86-64 | AArch64 |
| --- | --- | --- |
| Helpers, 4 of 119 | `asif_m64_normalize`, `asif_m64_cbrt_search`, `asif_m64_cbrt_guess`, `asif_m64_limbs` | the first three and `asif_m64_free` |
| Public functions, 4 and 3 of 38 | `as_if_exp_cr`, `as_if_sinpi_cr`, `as_if_log2_cr`, `as_if_powf_cr` | `as_if_exp_cr`, `as_if_sinpi_cr`, `as_if_log_cr` |

`make machine-bytes-ci` takes only the first three helpers for the portable
proof job. The separate [machine job](verification-tiers.md#jobs) runs the
whole list and the [binary32 branch controls](../tests/machine/bytes32.py)
even on a host lacking AVX-512.

So this is a small sample. A run of the whole list on 24 December 2026, one function at
a time and with `bytes.py` `0eb53246e368`, gave these results:

| Changes | x86-64 | AArch64 |
| --- | --- | --- |
| Found: the proof fails | 15 | 11 |
| *of these* an instruction | 8 | 7 |
| *of these* a constant or a table | 6 | 3 |
| *of these* a call of another function | 1 | 1 |
| The executor stops, and another byte took the place | 5 | 0 |
| Unknown at a limit, and another byte took the place | 17 | 3 |
| Not tried | 0 | 0 |

So each case had a result in the end, but on x86-64 it often took another byte. All 45
cases that have to pass did, and the byte that gives no instruction was refused for each
of the 15 functions.

The call of another function is a change of the instruction that loads the address of
`calloc`, `free` or `abort`. On x86-64 `asif_m64_limbs` calls `abort` in place of
`calloc`, and on AArch64 `asif_m64_free` calls `calloc` in place of `free`.

Three functions are only in the list for x86-64, because they do NOT pass on AArch64:

- `asif_m64_limbs`: no change of one byte there tests the proof with a call of another
  function. For `calloc` no single byte loads another address. With another function in
  place of `abort`, the program runs on into the next function, and the executor stops.
- `as_if_log2_cr` and `as_if_powf_cr`: the four changes of a constant that the script
  tries for each of them stop at Lean's limit on exponents, so the result is unknown.

The other functions have to be named, and most of them have not been tested by changed
bytes. For some the script cannot choose the bytes. They take the address of a table
that Lean has as a list of rows, and the script does not know the size of such a table.
It ends as UNKNOWN for them. On both machines these are `asif_m64_atan_unit`,
`asif_m64_atan_core`, `asif_m64_atan_word`, `asif_m64_exp_core`, `asif_m64_ln_ratio`,
`asif_m64_ln`, `asif_m64_pow_ln` and `asif_m64_sine_core`. The compiler has put
`asif_m64_atan_turn` into `atan_core` and `atan_word`, and `asif_m64_ln_reduce` into
`ln` and `pow_ln`. On x86-64 also `as_if_acosh_cr` and `asif_m64_log_special` cannot be
tested. They read a pair of constants that has no name in Lean.

Each of the 157 functions of an image has its theorem about the bytes, and `bytes.py
--theorems` checks that the proof of this theorem runs the program at the offset of the
function. What is missing is the test that the theorem fails for a changed byte. A
change that is found shows that the proof needs the byte. It does not show that the
changed code is wrong.

### The AArch64 images without a Mac

The words in the Lean files come from the library that Apple's linker made. `make image64-arm64`
links it again and compares all of it with the Lean files, on disk and in memory. It needs that
linker, so it runs by hand on a Mac.

`make image64-arm64-object` runs on any host and in CI. Clang makes the object file for
`arm64-apple-macos14` there, and [image64_object.py](../tools/image64_object.py) compares each
function in the Lean files with it, word by word.

The object files are made in each run and never stored. The library for the Lean files was linked
from a compile of the same sources with the same flags: both go through `compile_object` in
[image64.py](../tools/image64.py). Another version of Clang than 23.1.5 stops the check. If the
sources, the flags or the code that Clang makes of them change, the words differ and the check
fails. Nothing differs:

| Image | Functions | Equal words | Calls | Words for an address | Bytes of constants |
| --- | ---: | ---: | ---: | ---: | ---: |
| Binary64 | 157 | 6,262 | 528 | 204 | 13,488 |
| Binary32 | 148 | 18,062 | 1,591 | 834 | 33,176 |
| Leaf functions | 3 | 78 | 0 | 0 | 0 |
| Loops over arrays | 12 | 1,074 | 5 | 0 | 0 |
| Checks of quantized weights | 3 | 42 | 0 | 0 | 0 |
| The uniform filter of SciPy | 1 | 131 | 0 | 0 | 0 |
| All | 324 | 25,649 | 2,124 | 1,038 | 46,664 |

In the object file 3,162 of the words have a relocation, and the linker fills them in. The check
compares the instruction and its target:

- 2,124 are calls. In Lean each one has to go to the function that the relocation names.
- 1,038 belong to the address of a constant or of a slot for an import, two for each address. The
  object file has `adrp` with `add` or `ldr` there. Apple's linker makes `adr` or a load from an
  address out of one, and `nop` out of the other. The registers have to be the same. At the address
  in Lean all bytes of the constant have to be there, and if the constant has a name in Lean, it has
  to be the one with that name.
- Each byte of the constants in Lean has to belong to a constant that some instruction uses.
- A relocation of another kind, or in another form than these, is refused. None is skipped.

The check takes the places of the functions and of the constants from the Lean files. So these are
covered on a Mac only:

- that Apple's linker chooses these places and writes these words;
- the padding behind the last function;
- the imports. Here a slot only has to be the one that Lean names after `calloc`, `free` or `abort`.
  That the loader puts the address of this function there is compared on a Mac;
- the file of the library, and its memory in a program that loads it.

The linked code has also run on a Mac, by hand. The [record](../tests/isa/math32-image.json) of the
binary32 image has all 2³² inputs of each function, so each of its calls and constants that some
input reaches was used there. For the other images the command `compare` of
[image64_test.py](../tests/isa/image64_test.py) runs the functions, most of them on samples, and no
result of it is kept for AArch64. No test counts which calls and constants have run, and CI repeats
none of these runs.

The object files hold 64 functions that Lean does not have, 49 for binary64 and 15 for binary32. The
reason is how the images are made: `library.c` compiles the headers without `static` and with
`always_inline` in place of `inline`. So Clang writes each small helper as a function of its own,
although every caller has it inlined. No other function refers to one of them, and `-dead_strip`
removes them from the library. The check finds the same functions from the relocations, beginning at
the exported ones and at those with the attribute `used`, and requires that Lean has all others. In
detail:

- binary32, small helpers: `asif_df_2prod`, `asif_df_2sum`, `asif_df_fast2sum`, `asif_mc_f2u`,
  `asif_mc_recip_gap`, `asif_mc_sig`, `asif_mc_u2f`, `asif_mc_up64`;
- binary32, the C text behind the functions with the ending `_regs`, which return in registers what
  the header returns through a pointer: `asif_bessel_payne_hanek_source`,
  `asif_exp2_df_core_source`, `asif_exp_df_scaled_source`, `asif_mc_payne_hanek_source`,
  `asif_mc_sincos_reduced_source`, `asif_mc_trig_reduce_source`, `asif_tgamma_pos_df_source`;
- binary64, small helpers: `asif_m64_acosh_special`, `asif_m64_add_odd`, `asif_m64_atan2_edge`,
  `asif_m64_atan2_limit`, `asif_m64_atan_series`, `asif_m64_atan_turn`, `asif_m64_cbrt_above`,
  `asif_m64_d2u`, `asif_m64_dd_add`, `asif_m64_dd_div`, `asif_m64_dd_mul`, `asif_m64_dd_mul_d`,
  `asif_m64_dd_norm`, `asif_m64_dd_sqrt`, `asif_m64_div_size`, `asif_m64_dyadic`,
  `asif_m64_exact_code`, `asif_m64_exp_near`, `asif_m64_f2u`, `asif_m64_fast_two_sum`,
  `asif_m64_fixed_mul`, `asif_m64_half_turns`, `asif_m64_halves`, `asif_m64_hyper_level`,
  `asif_m64_hypot_above`, `asif_m64_hypot_sum`, `asif_m64_lead`, `asif_m64_ln_abs`,
  `asif_m64_ln_reduce`, `asif_m64_ln_tail`, `asif_m64_ln_twice`, `asif_m64_log1p_ratio`,
  `asif_m64_mid`, `asif_m64_mul_high`, `asif_m64_pow_tail`, `asif_m64_rsqrt_above`,
  `asif_m64_shift_mod`, `asif_m64_shift_odd`, `asif_m64_split32`, `asif_m64_split64`,
  `asif_m64_to_fix`, `asif_m64_turn_bits`, `asif_m64_two_prod`, `asif_m64_two_sum`, `asif_m64_u2d`,
  `asif_m64_u2f`, `asif_m64_wide_mod`, `asif_m64_widen32`, `asif_m64_zeros`.

The check fails if a function is only on one side, if its size differs, or if it has no word to
compare. Each run also plants defects and requires that all are refused: one changed bit in the text
of each Lean file, in the target of a call, in an address and in a constant, a relocation of an
unknown kind, a function without code, and nothing at all.

## Results

[real/AsIfReal/Machine](../real/AsIfReal/Machine) joins a theorem about the bytes
with the theorem about real numbers. The statements for the functions are in
[Spec.lean](../real/AsIfReal/Machine/Spec.lean) and
[Spec2.lean](../real/AsIfReal/Machine/Spec2.lean), once for all machines.

| Functions | x86-64 | AArch64 | Extra assumption |
|---|---|---|---|
| [`cbrt`](../real/AsIfReal/Machine/Cbrt.lean), [`rsqrt`](../real/AsIfReal/Machine/Rsqrt.lean) | proved | proved | none |
| [`hypot`, `hypotf`](../real/AsIfReal/Machine/Hypot.lean) | proved | proved | none |
| [`fma`, `fmaf`, `fmod`, `fmodf`](../real/AsIfReal/Machine/Exact.lean) | proved | proved | none |
| [30 functions with a slow path](../real/AsIfReal/Machine/Functions.lean): `exp`, `exp2`, `exp10`, `expm1`, `log`, `log2`, `log10`, `log1p`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `sin`, `cos`, `tan`, `sinpi`, `cospi`, `tanpi`, `asin`, `acos`, `atan`, `asinpi`, `acospi`, `atanpi`, `atan2`, `atan2f`, `pow`, `powf` | proved | proved | `Library`: `calloc`, `free` and `abort` behave as above |

For all argument words and callers satisfying `Ready`, eight functions have a
return guarantee. For the other 30 the [contract](../real/AsIfReal/Machine/Basic.lean)
allows either a correct return or `Ab` under the [library assumptions](../AsIf/Machine/Library.lean).
The slow path repeats a series with more limbs until rounding is decided.
[`base.h`](../kernels/math64/base.h) has two reasons to abort. Allocation may
fail, or `asif_m64_more` may be asked to double `n ≥ 2^54` limbs on a 64-bit
`size_t`. The [source theorems](math64-lean.md#from-c-to-lean) give sufficient
fuel per input in a model with unbounded memory. They give no uniform bound
that rules out the size guard.

[X86/Leaf.lean](../AsIf/X86/Leaf.lean) and [AArch64/Leaf.lean](../AsIf/AArch64/Leaf.lean)
do the same for small functions of [kernels/leaf_image](../kernels/leaf_image/library.c):
the guard and the scale of the RMS mean on both machines, and the rounding to `bf16` on
AArch64. They compute their Lean definitions.

### Binary32 functions

[kernels/math32_image](../kernels/math32_image/library.c) is an image of the 101 public functions
of [math_core_cr.h](../kernels/x86_64/math_core_cr.h) and of 47 helpers, one library for x86-64
Linux and one for AArch64 macOS. It includes the header as it is.
[boundary.h](../kernels/math32_image/boundary.h) says which helpers stay functions of their own;
all others are inlined. The bytes are in [X86/Image32.lean](../AsIf/X86/Image32.lean) and
[AArch64/Image32.lean](../AsIf/AArch64/Image32.lean), and the registers, the stack and the offset of
each function in the two files `Calls32.lean`. A program that includes the header gets other code,
because the compiler puts these functions into their callers. No theorem here is about that code.

[Functions32.lean](../real/AsIfReal/Machine/Functions32.lean) has the final theorems. They are
proved for 100 public functions with one result and for `sincosf`, on both machines. The 100 are
`expf`, `exp2f`, `exp10f`, `expm1f`, `exp2m1f`, `exp10m1f`, `logf`, `log2f`, `log10f`, `log1pf`,
`log2p1f`, `log10p1f`, `sinf`, `cosf`, `tanf`, `sinpif`, `cospif`, `tanpif`, `asinf`, `acosf`,
`atanf`, `asinpif`, `acospif`, `atanpif`, `sinhf`, `coshf`, `tanhf`, `asinhf`, `acoshf`, `atanhf`,
`erfinvf`, `cbrtf`, `rsqrtf`, `rcbrtf`, `sigmoidf`, `siluf`, `geluf`, `gelu_tanhf`, `softplusf`,
`logsigmoidf`, `mishf`, `softsignf`, `eluf`, `seluf`, `erff`, `erfcf`, `erfcxf`, `normcdff`,
`logndtrf`, `logerfcf`, `logitf`, `normcdfinvf`, `cloglogf`, `invcloglogf`, `erfcinvf`, `tgammaf`,
`lgammaf`, `digammaf`, `trigammaf`, `j0f`, `j1f`, `y0f`, `y1f`, `i0f`, `i1f`, `i0ef`, `i1ef`, `k0f`,
`k1f`, `k0ef`, `k1ef`, `e1f`, `e1ef`, `log1mexpf`, `invsoftplusf`, `lambert_w0f`, `dawsnf`, `sincf`,
`exprelf`, `log1p_div_xf`, `tanh_over_xf`, `atan_over_xf`, `sinh_over_xf`, `sigmoid_derivf`,
`tanh_derivf`, `coshm1f`, `logcoshf`, `sechf`, `exp_neg_sqf`, `rsqrt1pf`, `sqrt1pm1f`, `hypot1f`,
`lorentz_gammaf`, `norm_pdf_f`, `log_norm_pdf_f`, `cauchy_pdff`, `cauchy_cdff`, `log_cauchy_pdff`,
`laplace_cdff` and `gumbel_cdff`. `Spec32.X86` and `Spec32.Arm64` in
[Unary32.lean](../real/AsIfReal/Machine/Unary32.lean) say what such a theorem means: for every word
in the low half of the argument register the function returns in any state satisfying `Ready`, and the
low half of the result register is right as [Spec32.lean](../real/AsIfReal/Machine/Spec32.lean)
says. The upper bits of the argument are arbitrary, and nothing is said about the upper bits of the
result. The sign, payload and quiet bit of a NaN result are left open. `sincosf` writes its two
results to memory. `Sincos32` requires four readable and writable bytes at each destination
and `Ready` after hiding these ranges from the caller's state. Disjoint ranges give both
results. Overlap guarantees only the cosine. No function here calls the C library.
[Witness32.lean](../real/AsIfReal/Machine/Witness32.lean) shows for each of them that there are
states to which the theorem applies, for every argument word.

#### Checking an image and challenging a proof

[`image64_test.py`](../tests/isa/image64_test.py) flips bytes in a library and in
its Lean image to test the identity check. [`image32.c`](../tests/isa/image32.c)
exercises all input words. For 100 unary functions per image the recorded comparison
is a 64-bit digest against the scalar reference build, with quiet NaNs normalized.
Different outputs can have the same digest. `sincosf` is checked directly against
`sinf` and `cosf` of the same image by raw word. `python3 -B tests/isa/image32_record.py`
[checks the archive](../tests/isa/image32_record.py) without running the sweep or
building a library. Add `--arch x86` on Linux or `--arch arm64` on a Mac to
check the hash of that host's rebuilt library too.

The [x86 word comparison](scalar-words.md) adds live checks against
a separately built scalar candidate and an instrumented translation unit.
It includes the payloads of quiet NaNs, the final cosine when both
destinations coincide and the locations of the exported functions in
the mapped image. Its retained sums alone would be insufficient for
that claim.

To test whether a proof depends on a decoded branch, use
[`bytes32.py`](../tests/machine/bytes32.py) on `as_if_eluf_cr`.

```sh
python3 -B tools/lean_build.py AsIf.X86.Math32.Eluf AsIf.AArch64.Math32.Eluf
python3 -B tests/machine/bytes32.py
```

The procedure rebuilds the path from `Image32` to `Math32.Eluf` in private
for each case. First the unchanged `fn` must succeed under its `expm1f` callee
contract. Then one bit reverses `js` to `jns` at x86 offset `0x1205b`, or
`tbnz` to `tbz` at Arm offset `0x13adc`. The test checks the bytes, decoded
condition, length and target. Only an open goal in `fn` after a complete lift
with the expected proof missing counts as rejection. An unsupported encoding
at the same site must separately stop there with no decoder rule.

An unexpected proof outcome exits 1. Timeouts, resource limits and inconclusive
diagnostics exit 2. `--test` checks the plan and synthetic diagnostics in Python
without replaying Lean. This procedure targets one conditional proof per image.
It cannot establish a numerical error in the changed code or test the entire
composition in `Functions32.lean`.

#### How a proof is made

A public function is joined from three theorems:

1. The bytes compute the definition in [Source.lean](../AsIf/MathCore/Source.lean), if the functions
   that they call do. This is `fn` in one file for each function in
   [X86/Math32](../AsIf/X86/Math32/) and [AArch64/Math32](../AsIf/AArch64/Math32/), or in one file for a
   few small helpers. The callees are the list `callees` there, with their contracts.
2. The same for each callee. `Functions32.lean` puts these together, so no premise is left.
3. The definition is the rounded real number. These are the [theorems on
   `math_core_cr.h`](math-core-lean.md), which are older than this work.

Most files of step 1 are generated: the calls, the contract, and one line with the definitions to
unfold and the rules to use. The executor gives a program, and `word_goal` in
[Link32.lean](../AsIf/Machine/Link32.lean) turns it into a goal about words of 32 bits. `word_cases` in
[Cases.lean](../AsIf/Machine/Math32/Cases.lean) follows each path of the program and compares its end
with the definition. On the way it keeps the set of values that each word can have:

| File in [Machine/Math32](../AsIf/Machine/Math32/) | Contents |
|---|---|
| `Span`, `Range`, `Word`, `Entries` | Sets of words, and the intervals of operations and of tables |
| `Errors` | The interval of the error term of a sum or a product |
| `Bound`, `Binades` | The search for such an interval, and the same in parts |
| `Float`, `Signs` | A normal form for terms: places of signs, order of operands |
| `Flags`, `Cmn` | Conditions after a comparison, of numbers and of words |
| `Table` | Which table of the source is at which offset of the constants |
| `Exps`, `ExpZero`, `Scales`, `Logs`, `Rto`, `Sincos` | Rules for one family of functions |
| `ErfFacts`, `ExpFacts`, `ExpMiddle`, `ExpRange`, `ExpRules`, `LogFacts`, `RtoNum`, `ScaleFacts` | What is known of the result of a helper, for functions that use it again |
| `Cbrts`, `Cube`, `Halves`, `Rsqrt`, `Selus` | Rules for one or two functions each |
| `E1Tail`, `Tails` | The three helpers for large arguments of `e1ef`, `trigammaf` and `dawsnf`, by hand |
| `PairRange`, `PairDiv`, `DivRange` | The interval of a pair of floats after each step of `asif_df_*`, also for a quotient |
| `Loop` | Functions with a loop whose number of rounds depends on the argument |
| `Parts`, `OnParts` | A proof in parts, one theorem for each set of inputs |
| `Lets` | Names for the terms that a proof repeats, so that the kernel compares names and not the terms, and tests of a word that are proved for a variable, so that the kernel does not compute the word |
| `Lists`, `Rows` | Entries of a list of constants, and of a table with rows |
| `HardCases` | The search for the argument in a table of hard cases |
| `SignBit`, `TrigSign` | The sign bit of a word, and the sign of a constant factor |
| `TrigBessel`, `TrigPayne`, `TrigRange`, `TrigWord` | The reduction of the argument of the circular functions |
| `Erf`, `Erfinv` | The error function and its inverses |
| `Reflect`, `SineRange` | The distance to the nearest integer in the reflection formulas, and that the sine there is not zero |
| `AtanRecip`, `Bessel`, `BesselUp`, `Dawsn`, `DawsnRange`, `DigammaCall`, `E1e`, `ExpRels`, `GammaCall`, `GammaMask`, `Lambert`, `Lgamma`, `LgammaCall`, `LogerfcFacts`, `LogitFacts`, `Normcdf`, `Tgamma`, `TgammaCall`, `TrigMask`, `Trigamma` | Rules for one or two functions each |
| `BesselLast` | The definitions of `j0f` and `j1f`, split behind the table of hard cases |
| `LoopLoose` | Functions with cuts that change a float as a word behind the last cut, so that a NaN of the result can be another one than in the definition |
| `BesselRange` | The result of `i1ef` without its sign is not a NaN, for each argument behind the table |
| `BesselCuts` | The definitions of `y0f`, `y1f` and `i1ef`, split behind the table of hard cases and behind the quadrant of the phase |
| `Scale`, `ScaleTail` | `asif_mc_scale_df_pow2`, whose two files are written by hand |

`asif_bessel_payne_hanek` has a loop that tests the same condition in each round.
[Prune.lean](../AsIf/Machine/Prune.lean) leaves out the paths of the program that take two tests of
the same value in different ways, and `prune_wp` shows that the rest is enough. It takes the facts
about values from [Strip.lean](../AsIf/Machine/Strip.lean). The pass `strip` of that file removes
conditions that follow from ranges, and no proof uses it yet.

For `lambert_w0f` the step from the bytes to the definition needs that the iterates of its loop are
small enough for the conversion to an integer. This is about the definition only. The error bounds
of the iteration give it, so it is proved in
[LambertW0f.lean](../real/AsIfReal/Machine/LambertW0f.lean) and not in `AsIf`.

The intervals are needed because the machines and the definition differ for a NaN. A sum, a product
or a fused operation gives one fixed NaN in the definition and one of many on a machine. So wherever
the code takes a float as a word, the proof has to show that it is no NaN, or that each NaN gives the
same result.

The last step of a proof puts the operands of `+` and `*` on both sides into one order. The first
version of that order compared hashes of terms, which depend on the names of hypotheses. So the same
proof passed in one file and failed in another. A proof that passed was right all the same, because the
kernel checks it. The order now depends only on the form of the terms and on the order of the
hypotheses. [order.py](../tests/machine/order.py) takes the steps for `asif_mc_rto_add3` on x86-64 in
three files with other names and requires the same goals in all three. With the old comparison put back
they differ. This is one function on one machine, so it shows that the old fault is seen, not that no
rule depends on a name.

#### Conditions of the helpers

A public function has no condition. A helper has the contract that its callers need, and each caller
proves the condition where it calls. The conditions are in
[Contracts.lean](../AsIf/Machine/Math32/Contracts.lean). The helpers with a proof that are not in
this table hold for all words. The file also has statements about helpers without a proof. Some of
them may be false without a further condition, and no proof uses them.

| Helper | Condition |
|---|---|
| `asif_exp_df_scaled` | both floats have an absolute value of at most 2^22 |
| `asif_exp2_df_core` | the absolute value is at most 2^24 |
| `asif_mc_payne_hanek`, `asif_bessel_payne_hanek` | the absolute value is at least 2^-7, or the argument is a NaN |
| `asif_mc_sincos_reduced` | the first float has an absolute value of at most 2^26 |
| `asif_atan_pos_df` | the argument is from +0 to below 2^27 |
| `asif_eval_erf_pos_df` | the argument is below 2^30 and no NaN |
| `asif_erfcinv_tail_df` | the first argument is from 1 to below 2, and the second, an integer, from -160 to -3 |
| `asif_erfinv_central_df` | the first float has an absolute value of at most 1 |
| `asif_tgamma_pos_df` | the first float is from +0 to 64 |
| `asif_lgamma_log_df_pos` | the first float is not +0 |
| `asif_lgamma_log1p_df` | the first float of 1 plus the argument is not +0 |
| `asif_lgamma_sinpi_half_df` | the absolute value is at most 1.125 * 2^24 |
| `asif_lgamma_pos_df` | the first float is above zero, infinity included; if it is below 10, the second has an absolute value of at most 2^-16 |
| `asif_digamma_pos_df`, `asif_trigamma_pos_df` | the first float is from +0 to infinity; if it is below 10, the second has an absolute value of at most 2^-20 |
| `asif_trigamma_ge1_df` | the first float is from 1/2 to infinity; if it is below 10, the second has an absolute value of at most 2^-20 |
| `asif_mc_trigamma_tail` | the first argument is from 2^33 to the largest finite number |
| `asif_e1_le_df` | the argument is not +0 |
| `asif_mc_e1e_tail` | the first argument is from 2^25 to below 2^126 |
| `asif_mc_dawson_tail` | the first argument is from 2^14 to below 2^125 |

A float that a row does not name may be any word, also a NaN. The rows with "not +0" and those with
`payne_hanek` in the name allow a NaN and both infinities. In the others the named float is no NaN,
and it is an infinity only where the row says so; `asif_eval_erf_pos_df` allows the negative one.
The conditions are sufficient for the callers here. Nothing says that they are necessary, with one
exception: `asif_trigamma_ge1_df` adds 1 to its argument until it is at least 10. For -2^49 this
never ends, and for -54.5 it takes 65 rounds, more than the 64 that the definition in
[Source.lean](../AsIf/MathCore/Source.lean) allows. These numbers are from a calculation outside of
Lean.

#### What is trusted

Nothing besides what the theorems for binary64 need, and the following files, which have the same role
as those for binary64:

- the two images, whose bytes [image64.py](../tools/image64.py) compares with the linked libraries
  ([on AArch64 on a Mac only](#the-aarch64-images-without-a-mac));
- the entries, the argument registers and the stack frames in `Calls32.lean`, for the public
  functions. A wrong frame or register there makes a theorem about another call. For a helper such an
  error cannot give a wrong final theorem: it is used on both sides, in the proof of the helper and in
  that of its caller;
- the statements in `Spec32.lean`, `Words32.lean` and `Unary32.lean`.

The decoders, the machine, `Implements` and the condition on MXCSR or FPCR are the same files as for
binary64. The [tests of the x86-64 decoder](x86-micro.md) and of the [AArch64 decoder](arm-micro.md)
take every instruction of the binary32 images too. The tactics, the generated files, the tables of
`Table.lean` and the intervals are not trusted: they only make terms that the kernel checks.
The final theorem relates the linked bytes to the result specification without
assuming that the generator of `Source.lean` implements C correctly. A discrepancy
between C and Lean that preserves the specified outputs can survive these proofs.
Applying the theorem to a running program still requires matching the bytes it loads.

### Loops over arrays

[kernels/loop_image](../kernels/loop_image/library.c) is an image of the loops of three
experiments: the [line filters for SciPy](ndimage-lines.md), the
[correlation for pandas](pandas-corr.md) and the ordered RMSNorm of
[square_mean.h](../kernels/square_mean.h). Its bytes are in
[X86/ImageLoop.lean](../AsIf/X86/ImageLoop.lean) and
[AArch64/ImageLoop.lean](../AsIf/AArch64/ImageLoop.lean). A theorem about them is about
the functions in this image. The builds of SciPy and pandas compile the shipped kernels
with other flags, so no theorem here is about their machine code.

Three functions also have another entry than their source. A contract has only arguments
in registers, so these take a struct in memory in place of arguments that the C calling
convention puts on the stack of the caller.

| Function in the image | Shipped kernel | Its arguments on the stack | More loads in the image |
|---|---|---|---|
| `as_if_correlate_group` | `_correlate_group` in [lines.patch](../benchmarks/scipy_ndimage/lines.patch) | x86-64: 1 of 7, AArch64: none | 3 |
| `as_if_correlate_line` | none: SciPy has this loop inside of a larger function | the same, if it had the 7 arguments | 3 |
| `as_if_corr_lanes` | `corr_lanes` in [shared_corr.pyx](../benchmarks/pandas/shared_corr.pyx) | x86-64: 5 of 11, AArch64: 3 of 11 | 4 |

The last column compares the function with the same C code that takes the arguments, built
with the flags of the image. The additional instructions load the fields of the struct.
Other registers hold the integers, and the instructions for floating-point numbers are
the same ones in the same order. The command `entries` of
[image64_test.py](../tests/isa/image64_test.py) checks this for each machine. It does not
look at the shipped kernels. `as_if_corr_lanes` also works on its state in place, where
the shipped kernel copies it to arrays of its own and back.

#### Line filters

[X86/Lines](../AsIf/X86/Lines/) and [AArch64/Lines](../AsIf/AArch64/Lines/) have a theorem `right`
for each of these four functions on both machines. It says that the bytes of the function keep the
contract in [Machine/Lines](../AsIf/Machine/Lines/).

| Function | What the output array holds | Contract |
|---|---|---|
| `as_if_uniform_line` | the line of `LineBatch.uniformLine` | `UniformLine` in [Uniform.lean](../AsIf/Machine/Lines/Uniform.lean) |
| `as_if_uniform_group` | the 16 lines of `LineBatch.uniformGroup` | `UniformGroup` in the same file |
| `as_if_correlate_line` | the line of `LineBatch.correlateLine` | `Correlate.line` in [Correlate.lean](../AsIf/Machine/Lines/Correlate.lean) |
| `as_if_correlate_group` | the 16 lines of `LineBatch.correlateGroup`, with 8 results at once | `Correlate.group` in the same file |

[LineBatch.lean](../AsIf/Optimizations/LineBatch.lean) defines these lines loop by loop for any
arithmetic. The contracts take the additions, subtractions, products and quotients of binary64 with
rounding to nearest. The theorems say that each double of the output array is the one of the line,
or that both are a NaN: they hold **up to which NaN**. All other memory that the caller has is as
before.

The hypotheses, besides those of every theorem on this page:

- The input, the output and the struct with the filter are arrays that the function may read or
  write, and none of them goes past the end of the address space.
- The output does not overlap anything that the function reads. The input has the numbers that the
  C code reads and no more: `size + length - 1` rows for the uniform filter, and `size1` rows before
  and `size2` rows behind the results for a correlation.
- For the uniform filter `length` is at least 1. `size` may be 0.
- For a correlation the weights are around the middle weight, `size1` before and `size2` behind it,
  and a symmetric or antisymmetric filter has `size1 = size2`.

`UniformGroup.same` and `Correlate.same` compare the two contracts. If a group and a single line
read the same numbers, line `k` of the group is the line of the other function, double by double, or
both are a NaN. `LineBatch.batch_eq` says that a filter over a whole array gives the same words with
groups as with single lines, if the code of a group and of a line make the same choices. For these
bytes this premise is proved from the bytes **only up to which NaN**, so the conclusion for these
bytes holds only so too. The bits of a NaN are open.

The functions are a stand-in for the loops of SciPy. The theorems are about their bytes in this
image, not about a build of SciPy, and the correlations take their filter in a struct, as the table
above says. The image is built without fused products and without vectorizing. Clang does both in a build of
SciPy for a Mac, and there a line in a group and a single line can differ
[in the last bits](ndimage-lines.md#findings). The copies between the array and the buffers have no
theorem from bytes.
The loop over groups of the uniform filter is also proved from the C code of our patch for SciPy,
[below](#the-uniform-filter-of-scipy).

The hypotheses can hold together. For [each of the four functions above](../AsIf/X86/Lines/Witness.lean) there
is a state right before the call, with the arrays and the filter in memory, in which all of them hold.
[Witness.lean](../AsIf/Machine/Lines/Witness.lean) gives such arrays for the correlation with sizes to
2^20, lengths to 2^40, up to 16 lines and each kind of filter, and for the uniform filter with sizes and
lengths to 2^40.

[lines.py](../tests/machine/lines.py) changes one instruction at a time and requires the theorem to
fail. For these four functions it has 3 to 5 changes on each machine, 32 in all. The correlations have at
least one inside of the loop for each kind of filter. Each function also runs without a change. A run on 24
December 2026, one function at a time, found all 32, and the 8 runs without a change passed. It had the
proofs of commit `a133268f`, but `Corr.lean` as `30d147ba4496`, with the contracts of that commit and more
theorems, `lines.py` `ec6717d96547` and `bytes.py` `f4c4f84249b6`.

"Found" says that the theorem fails for the changed code, at an error that is not a limit of Lean. If the
executor stops in the changed code at a place where it does not stop without the change, the test calls the
case "refused" and does not count it as found, because this says nothing about the theorem. No case of this
run was refused.

To select the cases for each experiment, run the corresponding command.

```sh
python3 -B tests/machine/lines.py UniformLine UniformGroup CorrelateLine CorrelateGroup
python3 -B tests/machine/lines.py CorrColumns CorrCross CorrLanes
python3 -B tests/machine/lines.py SerialSum Tree Apply RmsRows
python3 -B tests/machine/lines.py UniformGroups
```

With no names the script includes `UniformGroups`. The recorded run ends with
status 2 because of two limits per machine [below](#controls). A change that
the proof accepts ends it with status 1.

For 9 other changes, in earlier runs on the same day, Lean gave up at one of its limits. They are
**unknown**, not found:

| Function | Machine | Offset | Change without a result | On concrete numbers |
|---|---|---|---|---|
| `as_if_uniform_line` | x86-64 | `0x1eb9` | `vsubsd` to `vaddsd` | another result |
| `as_if_correlate_line` | x86-64 | `0x1d80` | `vaddsd` to `vsubsd` | another result |
| `as_if_correlate_group` | x86-64 | `0x1749` | `vaddsd` to `vsubsd` | another result |
| `as_if_uniform_line` | AArch64 | `0x3b48` | `fsub` to `fadd` | another result |
| `as_if_uniform_group` | AArch64 | `0x37cc` | `fsub` to `fadd` | another result |
| `as_if_correlate_line` | AArch64 | `0x39e0` | `fadd` to `fsub` | another result |
| `as_if_correlate_group` | AArch64 | `0x3420` | `stp d3, d1` to `stp d1, d3` | another result |
| `as_if_correlate_group` | x86-64 | `0x17c4` | a load at -16, not at -8 | another result |
| `as_if_correlate_group` | x86-64 | `0x1891` | a load at -16, not at -8 | another result |

The test has 9 other changes in their place, chosen so that Lean can decide them. Six of the 9 without a
result swap an addition and a subtraction. For these six functions **no run shows that the proof refuses
such a swap**. For `as_if_correlate_group` on AArch64 one was found (`0x34c4`).

The last column is evidence of another kind. In
[LinesConcrete.lean](../tests/machine/LinesConcrete.lean) the changed code runs in the machine model of the
proofs, on numbers that the contract allows. "Another result" says that its output is not the one of the
unchanged code, so the theorem is false for the changed code. That does not show that the proof refuses it.
`make machine-lines-concrete` repeats these runs. It fails if a change gives no other result.

#### Shared correlation

The same two directories have a theorem `right` for the three functions of the shared correlation:

| Function | What the output arrays hold | Contract |
|---|---|---|
| `as_if_corr_columns` | the mean, the sum of squares and the two distances of each column after one more row | `Corr.Columns` in [Corr.lean](../AsIf/Machine/Lines/Corr.lean) |
| `as_if_corr_cross` | the sums of products after a block of rows, in the order of the rows | `Corr.Cross` in the same file |
| `as_if_corr_lanes` | the five sums and the count of each pair after all rows | `Corr.Lanes` in the same file |

`next_eq` and `row_eq` in that file connect the contracts with
[SharedCorr.lean](../AsIf/Optimizations/SharedCorr.lean), in binary64 with rounding to nearest. For
`as_if_corr_columns` and `as_if_corr_cross` they give the loops of that file. As for the line filters,
each double is the one of that loop, or both are a NaN, and all other memory that the caller has is as
before.

`as_if_corr_lanes` computes `codeLane` of
[SharedCorrWords.lean](../AsIf/Optimizations/SharedCorrWords.lean), block after block, up to which NaN.
`held_next` says it for one call: if the memory has the five sums and the count of that loop after `a`
rows, and the block has the next `b` rows, the memory has them after `a + b` rows when the code returns.
Before and after, each sum is the same double or both are a NaN, so the next block can start from there.
The count is equal as an integer. `codeLane` leaves out a row where x misses. The loop `lane` in
SharedCorr.lean takes a step with the factor 0 there, and the two differ as soon as a mean is infinite.

`held_words` is about such a lane whose five sums are finite in the end: they and the count are those of
`runMasked`, the loop over one pair of columns that takes the rows where both have a number. The words
are equal. Both theorems hold for any table in place of the reciprocals.

`held_next` asks that the block has its rows as `corr_masked` in the `.pyx` source writes them: 0 for a
missing number in the columns beside x, and 1 for each number that is there and 0 for one that is not, as
an integer and as a double. It says what the state is after one call. The rest is Cython and not proved:
that `corr_masked` starts with zeros, calls the code for block after block, writes these buffers before
each call and leaves state and count alone between two calls for the same lanes, and that a lane that does
not end finite goes to the old loop.

The hypotheses, besides those of every theorem on this page:

- The arrays may be read or written, and none of them goes past the end of the address space.
- An output does not overlap an input or another output.
- `as_if_corr_columns` has fewer than 2^63 columns.
- `as_if_corr_cross` has fewer than 2^63 columns and fewer than 2^63 - 4 rows, because it compares
  `i + 4 <= rows` with a sign.
- `as_if_corr_lanes` has at most 32 lanes and fewer than 2^63 rows, and each count is a place of the
  table of reciprocals. `held_next` also asks for fewer than 2^64 rows in all blocks together, and for a
  table that has the same entries from 0 to the number of these rows in every block.

The hypotheses of the contracts can hold together: `Witness.lean` gives arrays for up to 2^20 rows that
are up to 2^20 words apart, with 2^40 columns or 32 lanes, and a state right before each call. Those of
`held_next` can hold with them: `block_met` in [Witness.lean](../AsIf/Machine/Lines/Witness.lean) gives
such arrays for any numbers, any missing ones and any table, with the sums and counts of `codeLane` after
up to 2^40 rows, if a row has a word for each lane.

[lines.py](../tests/machine/lines.py) has 3 changes of one instruction for each function and machine, 18 in
all. The run [above](#line-filters) found all 18, refused none, and the 6 runs without a change passed. A
run before it, with other changes in 4 places, found 14 and refused none. For these 4 Lean gave up at its
limit of heartbeats. They are **unknown**, not found:

| Function | Machine | Offset | Change without a result | On concrete numbers |
|---|---|---|---|---|
| `as_if_corr_lanes` | x86-64 | `0x2118` | `add` to `sub` | another result |
| `as_if_corr_cross` | AArch64 | `0x3bf0` | `fadd` to `fsub` | another result |
| `as_if_corr_lanes` | AArch64 | `0x3d54` | `add` to `sub` | another result |
| `as_if_corr_lanes` | AArch64 | `0x3d1c` | `cbz` to `cbnz` | another result |

`as_if_corr_cross` has a loop over the sums for four rows at once and one for a single row. No change is
inside of the first, and only the one on AArch64 at `0x3bf4` is inside of the second.

The theorems are about these three functions in this image. They are not about the binary of pandas and
not about the entry of the kernel that [the study](pandas-corr.md) measures. `as_if_corr_lanes` takes its
arguments in one struct and changes `state` and `count` in place, which the `.pyx` source does not do.

#### Square mean of a row

The same two directories have a theorem `right` for `as_if_rms_ordered_rows` and for the three functions that it calls:

| Function | What it does | Module | Contract |
|---|---|---|---|
| `as_if_mean_serial_sum` | adds the squares of a row one after the other | `SerialSum` | `Square.serial` in [Square.lean](../AsIf/Machine/Lines/Square.lean) |
| `as_if_mean_tree` | adds them in 32 lanes, then the lanes in pairs, then the rest of the row | `Tree` | `Square.treed` in the same file |
| `as_if_mean_apply` | multiplies the row by one factor | `Apply` | `Square.apply` in the same file |
| `as_if_rms_ordered_rows` | leaves `x[i] * (1 / sqrt (mean + eps))` in `y[i]` | `RmsRows` | `Square.rms` in [Mean.lean](../AsIf/Machine/Lines/Mean.lean) |

For an empty row `mean` is +0. Otherwise it is the binary64 sum of the squares, added in the
order of the row, divided by `n` and rounded to binary32. The squares, the factor and the products are binary32, and each step rounds to nearest. The
code adds the squares in lanes first. It takes this sum only if a bound for the error shows that the sum
in the order of the row has the same mean, and else it adds them again in that order. `guard_mean` in
`Mean.lean` proves that this test is right. The theorem holds for every row, also with infinities and
NaNs. Each float of `y` is the one of the contract, or both are a NaN, and all other memory that the
caller has is as before.

The hypotheses, besides those of every theorem on this page:

- The code may read the row `x` and write the row `y`, and neither goes past the end of the address space.
- `x` and `y` are one row, or they do not overlap.

The length can be any unsigned number of 32 bits. The hypotheses can hold together: `rms_rows` in
[RmsWitness.lean](../AsIf/X86/Lines/RmsWitness.lean) has a state right before the call for each length, with
one row and with two.

The image has the portable branch of [square_mean.h](../kernels/square_mean.h). The branches with AVX2 and
AVX-512 are other machine code and have no theorem from bytes, and neither has a copy of the function that
a compiler puts into another function. The comparison with other implementations in
[`image_loop.c`](../tests/isa/image_loop.c) covers a sample of rows.

[lines.py](../tests/machine/lines.py) has 3 or 4 changes of one instruction for each function and machine, 26 in
all, and for each loop at least one inside of it or at its end. A run on 24 December 2026 with `lines.py`
`bd7d965379fa` and `bytes.py` `f4c4f84249b6` found all 26 and refused none, and the 8 runs without a change passed.
Runs before it had other changes. They refused none, and for 9 of them Lean gave up at one of its limits. These
are **unknown**, not found:

| Function | Machine | Offset | Change without a result | On concrete numbers |
|---|---|---|---|---|
| `as_if_rms_ordered_rows` | x86-64 | `0x221c` | `lea` of `n - 2`, not `n - 1` | not run |
| `as_if_rms_ordered_rows` | x86-64 | `0x225a` | `jne` to `je` | another result |
| `as_if_rms_ordered_rows` | x86-64 | `0x222c` | `cmovae` to `cmovb` | not run |
| `as_if_mean_serial_sum` | x86-64 | `0x101d` | `inc` to `dec` | a fault |
| `as_if_mean_tree` | x86-64 | `0x1109` | a load at -120, not at -124 | another result |
| `as_if_mean_tree` | x86-64 | `0x112b` | a load at -112, not at -116 | another result |
| `as_if_mean_tree` | x86-64 | `0x1149` | a load at -104, not at -108 | another result |
| `as_if_rms_ordered_rows` | AArch64 | `0x3e1c` | `sub` of 2, not 1 | not run |
| `as_if_rms_ordered_rows` | AArch64 | `0x3e50` | `b.ne` to `b.eq` | another result |

The last column is about the runs of [LinesConcrete.lean](../tests/machine/LinesConcrete.lean), as for the
[line filters](#line-filters). "A fault" says that the changed code reads memory that it may not read. The
three changes that were not run are in the test of the two bounds for the mean, and no numbers are known for
which they give another result. Read by hand, the one at `0x222c` only makes the function add the squares
in the order of the row more often. So that code may be right, and then no test can find the change.

### Quantized weights

[kernels/quant_image](../kernels/quant_image/library.c) has three small functions. Two are
the checks of the scales that [q4_columns.h](../kernels/x86_64/q4_columns.h) makes before
it [fuses a product and a sum](q4-columns.md). The third is `nearest_int` of llama.cpp
without its `assert`, which the [search for GGUF scales](gguf-quant.md) uses. All three
are copies. In a program the compiler puts these functions into their callers, and no
theorem here is about that code.

This image has the same flags as the images above. With them Clang uses `popcnt` in the last
test of `scales_ok`, whether at most one bit of a small scale is 1. The theorems are about this
build, and not about one with other flags, such as those of [columns.mk](../benchmarks/columns.mk).

The theorems are for both machines, and each says that the function returns and changes nothing in
memory. `weights_ok` and `scales_ok` say that the result is 1 if every scale of the row passes the
test that [QuantScale.lean](../AsIf/Optimizations/QuantScale.lean) assumes for a fused product and
sum, and 0 if one does not. The [row contract](../AsIf/Machine/Quant/Checks.lean)
requires readable space without address wraparound. An empty row passes.
`nearest_int` says that the result is the
nearest integer, and the even one of two, for a finite binary32 number with |v| <= 4194303. The limit
is needed: `above_limit` shows that the same steps give -4194304 for 4194304. Larger numbers,
infinities and NaN are outside of the contract. `level_word` puts the result of `nearest_int` into
`level_eq` of [LaneRange.lean](../AsIf/Optimizations/LaneRange.lean). That the rounded difference and
product of the search keep the order of their arguments is still a hypothesis there, and the code of
the search is not proved.

[quant.py](../tests/machine/quant.py) changes one instruction or constant of these functions, and
the theorem about the function has to fail. It does that for 24 chosen changes on both machines
together:

- 20 are found: the proof fails, and the executor runs the changed code to its end.
- 4 are **unknown**: they change the mask in `nearest_int`, two on each machine, and there Lean
  stops at its limit of depth.
- At none of the 24 does the executor stop or the decoder lack a rule. Two more cases are no
  instruction, `ud2` and `udf`, and there the decoder has no rule, as it must be.
- The other instructions are not tried: 28 of 39 on x86-64 and 35 of 42 on AArch64.

The 6 runs without a change pass. `quant.py` allows the four known depth
limits to coexist with exit status 0. Count them separately when reporting
the 20 proof rejections and two cases without a decoder rule.

[kernels/tile_image](../kernels/tile_image/library.c) has the tile of the same header,
`asif_q4_columns_tile`, for 1 and 8 tokens, each with a fused and with a separate product
and sum. It needs AVX-512 VNNI, so there is only an image for x86-64. The flags are those
of [columns.mk](../benchmarks/columns.mk) and some more, for example without a frame
pointer. A program gets other copies of the tile, inside of `asif_q4_columns_range`, and
no theorem here is about them either.
[X86/ImageTile.lean](../AsIf/X86/ImageTile.lean) also has the bytes of each function as a
list, for the machine in [AsIf/X86/ISA](../AsIf/X86/ISA).
[Four theorems](q4-columns.md#the-tile-from-its-machine-code) about these lists say that a tile
computes the recurrence of [QuantScale.lean](../AsIf/Optimizations/QuantScale.lean) for each output word.
They require a block count that fits, an aligned panel, correct stored sums,
the specified constants and memory permissions, and the scale checks for
the fused recurrence. The [eight-token case](../AsIf/X86/QuantColumns/Run8.lean)
also needs a stride of at least 16 output words and eight readable and writable
bytes below the stack pointer. Those bytes may change. The separate recurrence
allows a different NaN.

[image_quant.c](../tests/isa/image_quant.c) compares the small functions with their
definitions on all 2^32 numbers and on all 2^32 scales of one block. For rows with more
blocks it takes a sample. [image_tile.c](../tests/isa/image_tile.c) compares the tile with
scalar C code on a sample of panels.

[QuantTile.lean](../tests/isa/QuantTile.lean) shows for each theorem about the tile that its hypotheses
can be met. It also changes each instruction of the tiles' lists. 805 of these changes are found because
the list then gives another expression, address or access. For 174 more the check has no rule. The test
runs those in the model of the CPU with one set of numbers, and 156 of them give another result there.
The other 18 are unknown. Each of them changes the rounding mode of the conversion from an integer to a
float. If each block stores its sum, this integer is a sum of 32 products of at most 8 * 128. So it is
[at most 32768](../AsIf/Optimizations/QuantDot.lean) in size, and the conversion is exact in each mode. Seven more changes store another accumulator of an empty
row. They do the same, because all of them are zero, and they pass.

### The uniform filter of SciPy

[kernels/ndimage_image](../kernels/ndimage_image/library.c) has `_uniform_filter_groups`
of the [line filters for SciPy](ndimage-lines.md), for groups of 16 lines. The C code is
that of SciPy 1.18.1 with [lines.patch](../benchmarks/scipy_ndimage/lines.patch) at commit
`a08d0658`. The flags are those of SciPy's release build, `-std=c17 -O3 -DNDEBUG -fPIC`,
with some more for the layout that library.c names. So Clang makes SIMD code here, with SSE2 on x86-64 and NEON on AArch64. The patch
is in no release of SciPy, and its wheels come from other compilers, so no theorem here is
about their machine code.
[image_ndimage.c](../tests/isa/image_ndimage.c) compares the function with one scalar sum
for each line, on a sample of calls.

#### What is proved

`AsIf.X86.Ndimage.UniformGroups.right` and `AsIf.AArch64.Ndimage.UniformGroups.right` say that these
bytes keep the contract `callee` in
[UniformGroups.lean](../AsIf/Machine/Lines/UniformGroups.lean). `post_line` in the same file says it
for one line:

> With `G = lines / 16`, the function returns `16 * G`. For a line `k < 16` of a group `g < G` and
> `n < length`, the double `n` of this line in the output buffer is what `LineBatch.uniformLine`
> makes of the same line of the input buffer, or both are a NaN.

`LineBatch.uniformLine` in [LineBatch.lean](../AsIf/Optimizations/LineBatch.lean) is the loop of SciPy
for a single line: a sum from 0, then for each result one new number minus one old number, and a
division by `size`, in this order, in binary64 with rounding to nearest. No memory outside of the
output buffer changes. The places of this buffer behind the results keep their doubles, for a NaN
again up to which one.

The hypotheses, besides those of every theorem on this page:

- `lines` is not negative. For fewer than 16 lines nothing is read, and the theorem asks for nothing
  else.
- `length` is at least 1. `size` may be 0.
- The first six fields of both structs can be read. A line of a buffer has `line_length + size1 +
  size2` doubles. In the input buffer that is `size + length - 1` or more, in the output buffer
  `length` or more.
- The `16 * G` lines of the input buffer can be read, and those of the output buffer read and written.
- The output buffer meets neither the input buffer nor the two structs.

These hypotheses can hold together. `uniform_groups` for [x86-64](../AsIf/X86/Lines/Witness.lean) and for
[AArch64](../AsIf/AArch64/Lines/Witness.lean) gives a state right before the call in which all of them hold,
with 40 lines (two groups and 8 lines more), 100 results in a line and `size` 5. `uniform_groups_met` in
[Witness.lean](../AsIf/Machine/Lines/Witness.lean) gives the buffers and the structs for up to 2^16 lines,
lengths to 2^40 and up to 2^20 doubles on each side of a line of the input buffer.

#### Limits of this result

- **It is about the bytes of one compiler,** the pinned Clang 23.1.5, for x86-64 Linux and for
  AArch64 macOS. SciPy's 1.18.1 wheels come from GCC 14 on Linux and Clang 15 on the Mac, and the
  patch is in no release. No theorem is about the code of a wheel.
- **It is about the filter and not about its caller.** `NI_UniformFilter1D` copies the lines of the
  array to the input buffer, extends them at both ends, and copies the results back. That the exchange
  of the loops keeps the result there is [proved for a model](ndimage-lines.md), not for machine code.
- **Which NaN comes out is open.** On x86-64 and AArch64 it depends on the order of the operands, and
  the patch can keep another NaN than SciPy.
- The four functions of the [line filters](#line-filters) above are a stand-in with scalar code. This
  function is the C code of [our patch](../benchmarks/scipy_ndimage/lines.patch) for SciPy, word for
  word, with two doubles in each instruction. The correlation and the spline filter of the patch have
  no theorem about their own C code.

#### The same bytes as in SciPy's file

[library.c](../kernels/ndimage_image/library.c) has only this function. With the same flags Clang
makes the same bytes for it out of the whole patched `ni_filters.c`. [whole.txt](../kernels/ndimage_image/whole.txt)
records the hashes and the commands. The image files have these bytes too.

| | Bytes | Instructions |
|---|---|---|
| x86-64 Linux, SSE2 | 850 | 180 |
| AArch64 macOS, NEON | 524 | 131 |

#### Controls

[lines.py](../tests/machine/lines.py) changes one instruction at a time and requires the theorem to
fail. It has 8 changes for this function on each machine, and one run without a change.

A run on 24 December 2026 found 6 of the 8 on each machine, and both runs without a change passed. It
refused none, which would be a stop of the executor at the change. For the other two Lean gave up
at its limit of heartbeats. They are **unknown**, not found:

| Machine | Offset | Change without a result | On concrete numbers |
|---|---|---|---|
| x86-64 | `0x10c6` | `addpd` to `subpd` | another result |
| x86-64 | `0x1227` | `subpd` to `addpd` | another result |
| AArch64 | `0x3ea0` | `fadd` to `fsub` | another result |
| AArch64 | `0x3f50` | `fsub` to `fadd` | another result |

The last column is about the runs of [LinesConcrete.lean](../tests/machine/LinesConcrete.lean), as for the
[line filters](#line-filters): the theorem is false for the changed code.

So **no run shows that these proofs refuse a swap of an addition and a subtraction**.
Because of the unknown ones `python3 -B tests/machine/lines.py UniformGroups` ends with status 2.

[bits.py](../tests/machine/bits.py) with `x86 arm64` changes each bit of the code, one at a time. It runs
no proof. The executor computes the programs that the theorem is about, from the start and from the head
of each loop, for the right code and for the changed one:

| Machine | Changes | Other programs, or a stop | The same programs |
|---|---:|---:|---:|
| x86-64 | 6,800 | 6,612 | 188 |
| AArch64 | 4,192 | 4,112 | 80 |

The test has a list of the 268 changes with the same programs, each with its reason, and fails if a run
finds another set. In all of them the changed code does the same for the caller, or nothing reaches it:

| Machine | Changes | Reason |
|---|---:|---|
| x86-64 | 120 | Two paddings behind a jump, at `0x106e` and `0x1123` |
| x86-64 | 50 | The operand of the `nop` in front of a loop, at `0x10bc` and `0x11e8` |
| x86-64 | 11 | The bit R of the prefix, which these instructions ignore |
| x86-64 | 5 | Another form of the `xor` of a register with itself |
| x86-64 | 2 | A jump to the `nop` in front of the loop, and not behind it |
| AArch64 | 32 | A shift by 0 of another kind |
| AArch64 | 30 | Another way to clear a vector register |
| AArch64 | 14 | The same step or the same constant in another form |
| AArch64 | 4 | A register changes too whose value nothing reads |

The four swaps above are changes of one bit as well, and each gives other programs. This shows that the
executor sees a change. It does not show that the proof fails.
