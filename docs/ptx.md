# The math functions on NVIDIA GPUs

[PTX of the binary64 functions](../kernels/ptx/math64/library.ptx) ·
[PTX of the binary32 functions](../kernels/ptx/math32/library.ptx) ·
[Record of the runs](../tests/oracle/evidence/ptx64-full.json) ·
[Functions and proofs](math64-lean.md)

The C headers of the 38 [functions beyond 2³² inputs](math64-lean.md) and of the 100 functions of the
[math core](math-core-cr.md) are compiled to PTX, the documented instruction set of NVIDIA GPUs. The
text is tracked, and this page says what ran on a real device from exactly this text.

**This is a test, not a proof.** NVIDIA's `ptxas` turns PTX into the code of one GPU generation. That
code has no public specification, so nothing here is a claim about it beyond the inputs that ran. The
binary32 runs cover every input of a function. The binary64 runs are samples.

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
in the binary64 module of 7,507 instructions, and 148 in the binary32 module of 67,462.

## The runs

[ptx64_bundle.py](../tests/cross/ptx64_bundle.py) packs the PTX and the inputs, and
[ptx64_device.py](../tests/cross/ptx64_device.py) compiles them with `ptxas` and `nvlink` 13.0 and
loads the result with the driver library. No C++ and no `nvcc` is involved. The record has the hash of
each compiled module, and it is the hash of what was loaded.

| Architecture | Native instructions, binary64 and binary32 module | Device run |
|---|---|---|
| `sm_75` (Turing) | 15,280 and 78,056 | Tesla T4, driver 580.82.07, 2026-12-24 |
| `sm_80` (Ampere) | 16,288 and 78,168 | None |
| `sm_89` (Ada) | 16,376 and 78,160 | None |
| `sm_90` (Hopper) | 16,712 and 79,136 | None |
| `sm_120` (Blackwell) | 20,336 and 78,056 | None |

**Only one architecture ran.** For the others `ptxas` accepts the text, and nothing more is known. Colab
did not allocate such a GPU when it was asked, on the same day.

Each binary64 function ran on four sets of inputs. The device returns the digest of each block, and the
results themselves for the first block with a wrong digest.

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

**Result.** No result differed: 40,813,631,597 results of the 38 functions, and 100 × 2³² of the others.

## What the inputs reach

A second copy of the binary64 module has a counter in each of its 762 blocks, and it has to give the same
results. It ran on the three lists and on 2²⁶ pseudorandom inputs of each function.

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

Two rows show what such a test misses. **The missing carry** passed 2²⁶ pseudorandom inputs of each
function, and only the lists with inputs near a midpoint show it. In `pow` a kernel with it was still
running after more than a minute, where the correct one needs a fraction of a second. It was stopped,
has no record, and `pow` is not part of the row. **The rounding of the intermediate sum** changed no
result here, probably because the library allows for a larger error at that place. The comparison of the
text sees both.

## Limits

- Between the PTX and the result are `ptxas`, the driver and the chip. A run shows that they agree
  with the CPU on the inputs above, for the versions in the record. Another version needs another run.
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
```

The first needs only Clang. The second compares the record with the tracked files, and then checks that
it rejects corrupted copies. A run on a new device needs a checkout of CORE-MATH and a VM:

```sh
python3 -B tests/cross/ptx64_lists.py WORK CORE_MATH --blocks 4096 --core-blocks 1024
python3 -B tests/cross/ptx64_bundle.py WORK OUT
python3 -B colab/ptx64_session.py vasm-cpu --bundle OUT/ptx.tgz --out CUBINS --keep-cubins -- compile sm_75
python3 -B colab/ptx64_session.py vasm-t4 --gpu T4 --bundle OUT/data.tgz CUBINS.tgz --out RUN -- run 1024
python3 -B tests/cross/ptx64_lists.py WORK --find RUN > RUN/found.txt
python3 -B tests/cross/ptx64_record.py --write CUBINS/log.jsonl OUT/data/index.json OUT/data/plan.json RUN
```

`CUBINS.tgz` holds the compiled modules of one architecture. The session script stops its VM at the end,
also after an error.
