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
- the stack pointer has its alignment, and `c.frame` bytes below it are writable.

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
  `abort` has `Ab`. If `calloc` returns 0, the program calls `abort`. So `sin`
  returns the right result, or the program has called `abort`.

`Fn₀` implies `Fn`. `X64.fn_runs` and `A64.fn_runs` in
[Example.lean](../AsIf/Machine/Example.lean) show for each function that a state and a
C library meet all hypotheses of its theorem at once.

### What is proved

The executor and everything after it is not trusted.

- `run_sound` in [Run.lean](../AsIf/Machine/Sound/Run.lean): if the conditions of
  the program of `run` hold, every execution follows it to one of its ends.
- `implements` in [Function.lean](../AsIf/Machine/Sound/Function.lean): the
  kernel checks that each end is a return with the stack, the kept registers and
  the memory as above. If the conditions hold and the results are right, the
  function meets `Implements`. A call uses the `Implements` of the callee.
- `implements_cut` in [Segment.lean](../AsIf/Machine/Segment.lean): the same for
  loops, with an invariant at each head and a measure that gets smaller.

The tactics in [Lift.lean](../AsIf/Machine/Lift.lean) and
[Goal.lean](../AsIf/Machine/Goal.lean) only build terms that the kernel checks.

[defects.py](../tests/machine/defects.py) plants wrong rules in the executor and
the contract check, and requires a proof to fail for each one. It does not test the
files in the table. A wrong `mode` in `X64.cfg` or `A64.cfg` breaks no proof: only its
definition, the examples beside it and a reader guard it.

### Limits

- Not modeled: timing, interrupts, sticky exception flags, writes of other threads.
- `Library` is an assumption about the C library. Nothing tests it.
- The memory below the stack pointer may keep values of the function.

## Results

[real/AsIfReal/Machine](../real/AsIfReal/Machine) joins a theorem about the bytes
with the theorem about real numbers. The statements for the functions are in
[Spec.lean](../real/AsIfReal/Machine/Spec.lean) and
[Spec2.lean](../real/AsIfReal/Machine/Spec2.lean), once for all machines.

| Functions | x86-64 | AArch64 | Extra assumption |
|---|---|---|---|
| [`cbrt`](../real/AsIfReal/Machine/Cbrt.lean), [`rsqrt`](../real/AsIfReal/Machine/Rsqrt.lean) | proved | proved | none |
| [`hypot`, `hypotf`](../real/AsIfReal/Machine/Hypot.lean) | proved | proved | `hypot` on x86-64: the image is at an address divisible by 16 |
| [`fma`, `fmaf`, `fmod`, `fmodf`](../real/AsIfReal/Machine/Exact.lean) | proved | proved | none |

Each theorem is about all inputs. The other 30 functions of the library have no
theorem here yet.

[X86/Leaf.lean](../AsIf/X86/Leaf.lean) and [AArch64/Leaf.lean](../AsIf/AArch64/Leaf.lean)
do the same for small functions of [kernels/leaf_image](../kernels/leaf_image/library.c):
the guard and the scale of the RMS mean on both machines, and the rounding to `bf16` on
AArch64. They compute their Lean definitions.
