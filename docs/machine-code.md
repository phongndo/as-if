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

[defects.py](../tests/machine/defects.py) plants 81 wrong rules in the executor and
the contract check, one at a time, and requires a proof to fail for each one. It does
not test the files in the table. A wrong `mode` in `X64.cfg` or `A64.cfg` breaks no
proof: only its definition, the examples beside it and a reader guard it.

### Limits

- Not modeled: timing, interrupts, sticky exception flags, writes of other threads.
- `errno` is never set. The library is compiled with `-fno-math-errno`.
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

Each theorem is about all inputs. A function with a slow path returns the word of its
statement, or it has called `abort` because `calloc` returned 0. The slow path allocates
arrays of limbs and repeats a series with more limbs until the rounding is decided. That
this ends for every input is part of the [theorems on real numbers](math64-lean.md), but
no theorem bounds the number of steps.

[X86/Leaf.lean](../AsIf/X86/Leaf.lean) and [AArch64/Leaf.lean](../AsIf/AArch64/Leaf.lean)
do the same for small functions of [kernels/leaf_image](../kernels/leaf_image/library.c):
the guard and the scale of the RMS mean on both machines, and the rounding to `bf16` on
AArch64. They compute their Lean definitions.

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
