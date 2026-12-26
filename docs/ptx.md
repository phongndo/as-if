# The math functions on NVIDIA GPUs

[PTX of the binary64 functions](../kernels/ptx/math64/library.ptx) ·
[PTX of the binary32 functions](../kernels/ptx/math32/library.ptx) ·
[Record of the runs](../tests/oracle/evidence/ptx64-full.json) ·
[Functions and proofs](math64-lean.md)

The C headers of the 38 [functions beyond 2³² inputs](math64-lean.md) and of the 100 functions of the
[math core](math-core-cr.md) are compiled to PTX, the documented instruction set of NVIDIA GPUs. The
text is tracked. This page says what ran on a real device from exactly this text, and what the
[theorems about the text](#the-theorems) say.

NVIDIA's `ptxas` turns PTX into code for one GPU generation. The proofs stop
at the text of the `math64` module, which contains 33 binary64 and five
multi-argument binary32 functions. The device tests sample these 38 functions
and sweep every word for the 100 unary functions of `math32`. Both tests
compare digests.

## The text

`python3 -B tools/ptx64.py build` makes the modules with Clang 23.1.5 alone, without the CUDA SDK, and
`check` compares every byte. macOS on Arm and Linux on x86-64 give the same bytes. The headers are not
changed. Three things are decided in [library.c](../kernels/ptx/math64/library.c) and in the flags:

- **Calls.** The slow paths stay functions of their own, the same ones as in the CPU image, from its
  [list](../kernels/math64_image/boundary.h). So the text has 38 public functions and 117 internal
  ones, and a proof can treat one at a time.
- **Memory.** The slow paths call `calloc`, `free` and `abort`. [memory.c](../kernels/ptx/math64/memory.c)
  is 31 instructions over the `malloc` and `free` of the CUDA driver, whose heap the host sizes. An
  allocation without memory stops the kernel instead of returning a result.
- **Rounding.** Arithmetic has `.rn` and never `.ftz`. PTX keeps subnormal numbers unless `.ftz` asks
  otherwise. `check` refuses any other form, except conversions to an integral value.

`check` then plants an `fma.rm` for an `fma.rn` and the last bit of a constant in memory, and fails if
the comparison does not see them. `python3 -B tools/ptx64.py forms` lists the instruction forms: 219
in the binary64 module of 7,507 instructions, and 148 in the binary32 module of 67,462. It does not count
six `mov.b64 {tmp, %r}, %rd` of the binary32 module, which stand in braces on one line.

## The theorems

A theorem about a function of the binary64 module says that its **text** computes the function of the
[Lean definition](math64-lean.md). Clang's PTX back end is then not trusted for that function. The
form is `Fn₀` or `Fn` in [Fn.lean](../AsIf/GPU/PTX64/Fn.lean). The binary32 module has no such
theorems.

**Which functions.** All 38 public functions. [Public.lean](../AsIf/GPU/PTX64/Math64/Public.lean) has
their final theorems, and it does not build if one is missing or has the contract of a called function as
a hypothesis. `python3 -B tests/machine/ptx_public.py` prints the list and has to see 10 planted errors.

**To real numbers.** [PTX64.lean](../real/AsIfReal/PTX64.lean) joins these theorems with the proof
that the Lean definitions are correctly rounded. Its specifications are those of the
[compiled functions for the two CPUs](machine-code.md). In `Public.lean` some functions have one more
hypothesis, `Places`: some results of the Lean definitions are finite. It is not about the PTX, and
[Places.lean](../real/AsIfReal/Machine/Places.lean) proves it from the error bounds. So no theorem in
`PTX64.lean` has it.

**Which text.** [Library/](../AsIf/GPU/PTX64/Library) holds each function of `library.ptx` and
`memory.ptx` as one number, the bytes of its text, and the kernel of Lean reads the instructions from
it. `python3 -B tools/ptx64_text.py check` puts both modules together again from the Lean files,
compares every byte, and has to see 14 planted defects. It also refuses the listed kinds of
[text that the semantics does not see](#what-the-semantics-does-not-see). `HasMath64 W` says that the module `W` on the
GPU contains these 158 functions and 10 tables. It can contain more, such as the kernels that call
them.

**Outcomes.** From a permitted start state, [`Comes`](../real/AsIfReal/PTX64.lean)
requires every execution in the model to reach one of the following outcomes.

- **Return.** At `ret` the function gives the specified word. For a NaN result
  any NaN is allowed.

- **No room for a call.** A real thread has a limited memory for its calls, and PTX does not say how
  much. So in the model a thread may stop at every call. The theorems say what a function returns if the
  thread does not stop, and **nothing about how much `.local` memory is enough**. That a thread stops if its
  memory is not enough is assumed. The CUDA C++ Programming Guide 12.6 supports this in 3.2.13, but does not
  say it: the kernel call fails with a stack overflow error or, without a debugger, with an unspecified
  launch error. It does not say that the thread stops before it uses damaged memory, and a thread that goes
  on with such memory is not covered.
- **`trap; exit;`**, which is what [memory.c](../kernels/ptx/math64/memory.c) makes of `abort`. Only a
  function with a slow path can end there, for example if `malloc` returned 0. It never returns a
  wrong result instead.

**System calls.** `Fn₀` requires no allocator contract but still permits a stop
at a call with full local memory. It covers eight functions,
`cbrt`, `fma`, `fmaf`, `fmod`, `fmodf`, `hypot`, `hypotf` and `rsqrt`. For the other 30, `Fn` assumes
`System W`, in [Machine.lean](../AsIf/GPU/PTX64/Machine.lean), about the two system calls that the text
uses:

- `malloc` returns 0, or the address of a new block with any contents. The block does not overlap
  what the thread can already read. Its address is a multiple of 8; the CUDA Programming Guide
  promises 16.
- `free` gets 0 or such a block, and takes the block away.
- Both return, and change nothing else that the thread can read (`External`).

There is no `calloc` on the GPU. That `asif_ptx_calloc` returns a block of zeros, or 0, is
[proved](../AsIf/GPU/PTX64/Math64/Memory.lean) from its text.

**The assumptions can be met.** `fn_runs` in [Example.lean](../AsIf/GPU/PTX64/Example.lean) gives a
start for each function of the library and all arguments of its contract, in a module and with a system
that satisfy all assumptions at once. Its `malloc` can return a real block (`malloc_free_runs`). So no
theorem holds for an empty reason.

**Alignment.** `ld.b64` and `st.b64` need an address that is a multiple of 8, and a proof has to show
it at each of them. No public function takes a pointer, so no theorem about one has a condition on
alignment.

**NaNs.** PTX leaves the bits of most NaN results open, and the proofs allow all of them. In 15
functions a later instruction reads the bits of an `abs.f64` or `neg.f64`
(`loose_functions` in Example.lean). They are right for every NaN there.

What has to be read, because nothing proves it:

| File | Contents | Evidence |
|---|---|---|
| [Text.lean](../AsIf/GPU/PTX64/Text.lean), [Func.lean](../AsIf/GPU/PTX64/Func.lean) | From the bytes to instructions and functions | Definitions. [ptx_public.py](../tests/machine/ptx_public.py) has ten wrong spellings that the reader must refuse |
| [Insn.lean](../AsIf/GPU/PTX64/Insn.lean) | The meaning of each instruction, after the PTX manual 9.5 | [384 tests](../tests/isa/ptx-forms-t4.json) on a Tesla T4 with edge values, no wrong word. Not tested: `ld.param.v2.b32` and `st.param.v2.b32`, which `sin`, `cos` and `tan` use, `rem` by 0, misaligned addresses, `exit` and `trap` |
| [Machine.lean](../AsIf/GPU/PTX64/Machine.lean) | Calls, memory, the ends of a thread, `System` | Definitions; `System` is assumed |
| [ptx64_text.py](../tools/ptx64_text.py), [ptx_rules.py](../tools/ptx_rules.py) | That the numbers in Lean are the tracked text, and that it has none of the faults that `ptx_rules.py` lists | 14 planted defects and 148 wrong texts |

The reader takes only the spellings that it lists, and refuses a function with any other one. Until
2026-12-24 it took five that mean something else in PTX or do not exist there: a decimal with a 0 in
front (`021` is octal, and was read as 21), a decimal of 2⁶⁴ or more (read modulo 2⁶⁴), `%rd01` and a
bare `%rd` (read as `%rd1` and `%rd0`), and `cvta.shared` or `cvta.const` (read as a plain copy). It
also did not look at the type of a register in `.reg` or at the word after `.pragma`. A search of the
tracked files found none of these spellings, so no theorem changed. Changes of single bits in the text of
four functions had shown the first and the last of the five.

[bits.py](../tests/machine/bits.py) now changes each bit of these four texts, one at a time. Of 95,712
changes 11,524 give the same programs in Lean. Of these `ptx_rules.py` refuses 205, such as a missing
`cvta`, and accepts those in comments and 39 others. These are in a list with their reasons: more
registers are declared than used, or the line of a `.pragma` becomes a comment. The test runs no proof, so
it does not show that a proof fails for the other changes. It says nothing about other functions or about
`ptxas`.

**One step beyond the manual.** `asif_m64_ln_term` takes the addresses of two parameters with `mov`,
chooses one with `selp` and reads it with `ld.param`. The manual puts such an address into the `.local`
space (5.1.6.4, 9.7.10) and calls an access through another space undefined (6.4.1). `Insn.lean` says
that it reads the parameter (`Names.selected`), and gives no meaning to any other `ld.param` through a
register. This is an assumption: one Tesla T4 with `ptxas` 13.0 did so. The public functions `exp`,
`exp2`, `exp10`, `log`, `log2`, `log10`, `pow` and `powf` reach this place. No other instruction of the
text reads a parameter through a register. LLVM writes this form for `return c ? p : q;` already
([draft report](upstream/llvm-nvptx-selp-param.md)).

**One reading of the manual.** By 7.1 every `st.param` for a call "must immediately precede the
corresponding call instruction", and `ld.param` must follow it, "without any control flow alteration". We
read this as a rule about control flow. In 57 of the 524 call blocks of the binary64 modules, and in 2 of 77
in the binary32 module, other instructions stand between the first `st.param` and the call: loads, moves,
additions and `cvta`. Between a call and its `ld.param` there is nothing in any of them.

### What the semantics does not see

The semantics in Lean gives a meaning to some texts that PTX leaves undefined, does not allow or reads in
another way. A byte in `.local` and its generic address are one number there, so a missing `cvta` changes
nothing. The copies of parameters lie right behind the variable in `.local`. A parameter is known by its
bytes and not by its declared alignment, and a register by its name and not by the block that declares it.
A theorem about such a text would say nothing about a GPU. `python3 -B tools/ptx64_text.py check` requires
that the tracked modules have none of the faults that [ptx_rules.py](../tools/ptx_rules.py) lists, and it is
trusted for that, as for the comparison of the text. The rules, with the sections of the manual that the file
names:

- **State spaces.** Each access gets an address of its own space, on every path of the text. An address in
  `.local` or `.global` goes to memory, to a call or into other arithmetic than an offset only after
  `cvta`. An offset has at most 32 bits.
- **Variables.** An access with a known offset stays in the variable that its address comes from. An address
  of a parameter only gets such offsets, nothing is stored through it, and its function has no variable in
  `.local`. For another offset the proof has to show it: in Lean, nothing known lies around the one variable.
- **Numbers and names.** Integers are decimal. In PTX a 0 in front makes a number octal, also in a table. A
  name has one meaning in a function, so that no variable hides another one.
- **Parameters.** They are declared, and an access is within their size and alignment. Nothing writes an
  input or reads the result of its own function.
- **Calls.** No label, branch or guard stands between the first `st.param` and the last `ld.param` of a
  call, and nothing between the call and `ld.param`. The arguments and the result have the type, the size and
  the alignment of the called function, and the module has this function before the call.
- **Registers.** Each is declared with its width, and its number is below the declared count. An inner block
  declares only `tmp`, a new one each time. The two registers of a pair that is written are different. A
  carry goes only from one instruction to the next.
- **Branches.** `bra.uni` has no guard, and every path ends with `ret`, `exit` or `trap`.
- **The module.** It is for `sm_75` with addresses of 64 bits and without options, and has only functions and
  tables, each name once.

This holds for the 158 functions with 7,538 instructions and 524 calls that the theorems are about, and also
for the binary32 module, with one exception: the `ld.param` of `asif_m64_ln_term` above. The check has to
refuse 148 wrong texts, each for its own reason, and to accept a right one. It takes away each of the 60
places in the rules that report a fault, one at a time, and one of the 148 has to notice it. It also has to see
a `mov` in the place of each `cvta` of the tracked text, one at a time: 86 in the binary64 modules and 96 in
the binary32 module. The list of rules comes from reading the manual next to the semantics and from two
reviews, so a kind of fault that nobody thought of can be missing.

The check also lists the registers that are read where some path has not written them. There are none in the
binary64 modules. In the binary32 module there are three, `%r1392` and `%r1393` in `erfcxf` and `%r939` in
`j1f`. No input takes these paths, because the same predicate is tested before. No theorem is about that
module.

**What is outside.** The theorems end at the PTX. `ptxas`, the code of the GPU (SASS), the linker, the
driver and the chip are not in them, and neither are other threads: these must not write the memory
that the function reads. For all of this there are only the runs below.

[`tests/machine/ptx.py`](../tests/machine/ptx.py) changes one statement or one byte of a table in the
tracked text and takes it through the generator, the parser and the executor to the theorem of that
function. The parser has to refuse each change of its fixed kinds or read another function, and for a
sample of the changes the proof has to fail. It does not change declarations. A proof that fails shows
only that it needs the statement, and nothing here is about `ptxas` or a GPU. A limit of time, depth or
memory counts as unknown. If the executor stops in the changed text, for example at a branch to a place
without a statement or on a path that does not end, the change is `refused`. The theorem fails then too, but
only because the text is outside of what the executor can do, so this is not counted as found. The script
then tries another change. In the runs of the five functions below no change was refused.

Its default run of 2026-12-24 changed one statement in each of three functions, `asif_m64_normalize`,
`asif_m64_copy` and `asif_m64_trig_above`, and each time the proof failed. The six texts that have to pass
did. Of the 30,343 possible changes in all functions the parser refused 1,334, and it read each other one as
another function.

`pow` and `powf` ran on the same day (`python3 -B tests/machine/ptx.py as_if_pow_cr`, and the same with
`as_if_powf_cr`). For `pow` 1 change was found: the proof failed for `max.s64` in the place of a `max.u64`. For
`powf` 1 was found and 1 is unknown at a limit of Lean. With an `add.rn.f64` in the place of a `mul.rn.f64` Lean
came to its limit of heartbeats, so nothing is known about that change. The test then took another target of a
branch, and there the proof failed. No change was left that did not run. **The proofs of the other functions did
not run with a changed statement.**

## The runs

[ptx64_bundle.py](../tests/cross/ptx64_bundle.py) packs the PTX and the inputs, and
[ptx64_device.py](../tests/cross/ptx64_device.py) compiles them with `ptxas` and `nvlink` 13.0 and
loads the result with the driver library. No C++ and no `nvcc` is involved. The
logged module hashes at load time match the build log. The compiled modules
themselves are outside the archive.

| Architecture | Native instructions, binary64 and binary32 module | Device run |
|---|---|---|
| `sm_75` (Turing) | 15,280 and 78,056 | Tesla T4, driver 580.82.07, 2026-12-24 |
| `sm_80` (Ampere) | 16,288 and 78,168 | None |
| `sm_89` (Ada) | 16,376 and 78,160 | None |
| `sm_90` (Hopper) | 16,712 and 79,136 | None |
| `sm_120` (Blackwell) | 20,336 and 78,056 | None |

**Only one architecture ran.** For the others `ptxas` accepts the text, and nothing more is known. Colab
did not allocate such a GPU when it was asked, on the same day.

Each of the 38 functions ran on the available sets below. The device returns the digest of each block, and the
results themselves for the first block with a wrong digest. The `digest` in a row of the record is that
of the CPU, except in the sweeps of all 2³² words. That the GPU gave the same shows in `wrong_blocks`.

| Set | Inputs of one function | Reference |
|---|---|---|
| Edges | 12,996 to 85,184: zeros, all powers of two and their neighbors, infinities, NaNs, both signs | The same headers on an Apple M5 Pro, and CORE-MATH |
| Tests | 21,987 to 1,744,000 from the [tests](../tests/kernels/math64), most of them near a midpoint | The same, and MPFR |
| Hard cases | 9,168 to 65,526 from CORE-MATH's lists, for the 34 functions that have one | The same headers, and CORE-MATH |
| Pseudorandom | 2³⁰ = 1,073,741,824 | The same headers, and CORE-MATH |

CORE-MATH has no `fma`, `fmaf`, `fmod` or `fmodf`. There the second reference is the CPU's instruction
or the library of macOS. CORE-MATH is an outside checkout at a revision that the record names. Its
code and its lists are not in this repository. NaNs are compared as a class. For a signaling NaN only the
results of the headers are the reference, because C leaves the result open.

The 100 binary32 functions ran on all 2³² words. Each digest equals that of the x86-64 build in
[ports-full.json](../tests/oracle/evidence/ports-full.json). The earlier T4 entry of that file is for
the C++ source, compiled by `nvcc`. This one is for the tracked text.

**Result.** The T4 record reports zero mismatching block digests for
40,813,631,597 sampled inputs to 38 functions. It also reports matching
digests for all 100 full sweeps. Multiple output errors can cancel in a digest.

## What the inputs reach

A [second copy](../tests/cross/ptx64_cover.py) of the `math64` module has
a counter in each of its 762 blocks. Its block digests must agree with the
reference. It ran on the available lists and on 2²⁶ pseudorandom inputs per function.

752 blocks ran. The code that allocates memory ran in 30 functions, between 28,624 times for `atan2f` and
1,159,982 times for `tan`. The other eight never allocate on these inputs. The 10 blocks that never ran
are not tested at all:

- Seven double the precision after a first slow attempt that did not decide, in `ln_side` and in the six
  steps `trig_above`, `tan_above`, `sinpi_above`, `tanpi_above`, `atan2_above` and `atanpi_above`. The
  same step ran once in `hyper_above`, for `log1p`. One more, in `ln_ratio`, serves such a precision.
- Two stop the kernel: one if there is no memory, one if the precision would overflow.

## Planted defects

Each defect is one change in the text, which then goes through the same `ptxas` and the same test.

| Change | Tested | Seen by |
|---|---|---|
| Last bit of a reduction constant of `exp` | `exp` | All four sets |
| `cvt.rmi` for `cvt.rni` in `exp` | `exp` | All four sets |
| `cvt.rm` for `cvt.rn` in `fmaf` | `fmaf` | All three sets |
| One byte of the table of `sin`, by 1 | `sin`, `cos` | All four sets |
| No carry in one 64-bit product | `exp`, `log`, `sin` | Tests and hard cases of `exp` and `log`. Nothing in `sin` |
| `add.rm` for `add.rn` in an intermediate sum of `exp` | `exp` | Nothing |
| One digit of a coefficient of `atanhf` | `atanhf` | The sweep |
| `add.rm` for `add.rn` in the last step of `softsignf` | `softsignf` | The sweep |

For each wrong set the record names one input with the word of the device and that of the CPU.
A wrong last bit in one of 2³² binary32 results changes the digest, in all four trials.

Two rows show what such a test misses. **The missing carry** survived 2²⁶
pseudorandom inputs each for `exp`, `log` and `sin`. Only the tests and hard
cases of `exp` and `log` exposed it. An attempt with `pow` was stopped and
has no record. Its outcome remains unknown. **The intermediate rounding
change** gave no observed mismatch. Comparing the texts detects both edits
independently of whether they change any output.

## Limits

- Between the PTX and the result are `ptxas`, the driver and the chip. No theorem covers them.
  The digest comparison is specific to the versions and inputs in the record.
- If a binary32 digest were wrong, the test would not name the input.
- `cuobjdump` lists `.FTZ` and directed roundings in the native code that the PTX does not have. In the
  `sm_75` listing all of them were traced. `ptxas` writes out each of the 84 `rcp.rn.f32` with one
  `FADD.FTZ` and each of the 25 `sqrt.rn.f32` with two `FMUL.FTZ`. The rest is in NVIDIA's subroutines for
  division and roots, and in the integer remainder of `fmod` and `fmodf`. That these steps are right is
  NVIDIA's claim. Here it was only tested. The record has the hash of the listing, not the listing. The
  other architectures have as many such marks, and nobody looked at them.
- Running out of memory was not tried. The heap had 1 GiB.
- The record has the time of each run, but it is not a benchmark.

## Repeat it

```sh
python3 -B tools/ptx64.py check
python3 -B tests/cross/ptx64_record.py
make ptx64-lean
make replay proof-real
```

The first needs only Clang. The [archive reader](../tests/cross/ptx64_record.py)
regenerates instrumented and altered PTX, checks the compile and link commands
for all five architectures, and compares recorded build and load hashes. It
also checks counters, expected trials, and witnesses for mismatches. Removing
the missing-carry trial for `sin` must fail even though it found no difference.
These checks cannot reconstruct a cubin or independently recompute the T4 outputs.

[`make ptx64-lean`](../kernels/targets.mk) checks text identity and public
theorem coverage and computes `expected.bin` from the current Lean semantics
for the [T4 instruction tests](../tests/isa/ptx-forms-t4.json). Running
[`ptx_forms_record.py`](../tests/isa/ptx_forms_record.py) without the generated
directory skips that comparison. The last line replays the proofs and checks
their connection to real numbers.

A new device run needs a checkout of CORE-MATH and a VM.

```sh
python3 -B tests/cross/ptx64_lists.py WORK CORE_MATH --blocks 4096 --core-blocks 1024
python3 -B tests/cross/ptx64_bundle.py WORK OUT
python3 -B colab/ptx64_session.py vasm-cpu --bundle OUT/ptx.tgz --out CUBINS --keep-cubins -- compile sm_75
python3 -B colab/ptx64_session.py vasm-t4 --gpu T4 --bundle OUT/data.tgz CUBINS.tgz --out RUN -- run 1024
python3 -B tests/cross/ptx64_lists.py WORK --find RUN > RUN/found.txt
python3 -B tests/cross/ptx64_record.py --write CUBINS/log.jsonl OUT/data/index.json OUT/data/plan.json RUN
```

`CUBINS.tgz` holds the compiled modules of one architecture. The session script stops its VM at the end,
also after an error. The last command writes the tracked record for the supplied
runs. A single-architecture record is partial. Check the complete archive without
`--write` to require all five builds and the T4 run.
