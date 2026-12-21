# What a passing check establishes

## Reproduced false positives

These paths at `f58634cd` matched the inherited `75a79f76` files.
The experiments below exercise the readers on local copies or in memory.
They show that bad evidence could be accepted. They do not show that the
archived measurements were fabricated.

* `python3 tools/discover.py --task gelu_gate --verify-lean
  AsIf.AbsentCIProbe` reported a failed build but exited zero.
  A successful replay of any supplied module also stamped all numerical
  candidates with the same success string. It did not check a theorem
  connecting that module to a candidate. The driver never ran the
  advertised axiom audit. The GELU and SiLU cases printed two error
  counts and kept only GELU. Replacing the SiLU count with a nonzero
  value still gave a zero-error report. The smoke test depended on
  Python `assert`, which disappears under `python3 -O`.
* In each of the four retained pass-cost studies, replace every timing
  line with `-100000.0000 (987.0%)` followed by its original pass label.
  `benchmarks/passes.py` reported positive 100,000-second medians.
  The match ignored the sign, number of fields and percentage range.
  The two generic replay commands also accepted a different study
  or missing fixture and tool identities.
* After `make bfone-row-proof bfone-proof bfpack-proof`, import
  `CheckBFOne`, `CheckBFOneRow`, `CheckBFPack` and `CheckBFPackRow`
  with `LEAN_PATH=build`. For each name, get the module index from the
  environment and inspect `env.header.moduleData[idx.toNat]!.constants`.
  The four arrays were empty despite 5, 2, 6 and 4 source examples.
  The examples were checked during elaboration. No generated lane
  declaration survived for the subsequent fresh replay.
* `tools/ci.sh proofs` skipped the entire extended `check` prerequisite
  list when any requested CPU feature was absent. This lost architecture-
  independent checks, including compiler proofs and the independent
  oracle regression corpus. Meanwhile `kernels` invoked `test-discover`
  unconditionally, which built C with `-mavx512f -mfma` even though the
  programs used scalar C.

The same distinction matters for live experiments. Replaying stored
observations can test identities, completeness and arithmetic. It cannot
establish that a named device executed the program or that the current
source still produces the archived outputs.

## Screening, proof and timing

The [discovery driver](../tools/discover.py) builds scalar C using
explicit `fmaf`, skips the old unpaired stopwatch and reports
the three root candidates independently. Its ordinary root screen
tests 65,536 evenly spaced significands in each of two binades plus
12 boundary inputs. `--exhaustive-mantissa` visits every significand
in those binades. Neither command covers all input words. The
polynomial screen uses 4,097 points per polynomial, with references
rounded from host double calculations. These observations cannot
establish a uniform error bound or minimax optimality.

The [regression suite](../benchmarks/test_discover.py) requires the
planned records and sample sizes and counts GELU and SiLU separately.
The screen uses the same libm functions for search and neighborhood
comparisons. The independent check instead brackets the two adjacent
binary32 inputs at thresholds 1/2, 1 and 2 with rational arithmetic.
For positive `x<3` it brackets `exp(−x)` and the integral from 0
to `x` of `exp(−t²/2)` with consecutive alternating-series partial
sums. The late terms decrease because the ratio is at most `9/(2n)`
at term `n`. It bounds π by Machin's identity and alternating
arctangent sums. All signs needed for squaring are checked. Thus
the six **real-function** decisions change across the claimed
boundaries. This test makes no statement about a particular rounded
library invocation or FP flags. An optimizer replacing comparison
of a rounded result needs the rounding cut for that result too.

The optional `--verify-lean AsIf.…` runs the project proof audit and
replays only a named project module and its imports with the pinned
checker. Failure propagates to the shell. A replay supplies no link
from a discovered candidate to a theorem. The JSON fields for candidate
proofs remain unverified. Use the [benchmark protocol](../benchmarks/README.md)
separately for changes in speed.

## Compiler cost archives

The [pass reader](../benchmarks/passes.py) distinguishes a new report
from a retained study. `--retained` requires the expected study, the
planned fixture and arm sequence, strict LLVM 23 timing columns and
labels, and a pinned digest of the entire canonical JSON object. This
also binds library and fixture digests, tool versions, revision and
observations. The [mutation tests](../benchmarks/test_pass_integrity.py)
include syntactically valid replacements as well as malformed records.
`--show` checks format on new reports without asserting a historical
identity. No hash authenticates a measurement or extends a speed
claim to a changed plugin.

## More false positives at `13bf30fa`

All three readers below were unchanged from `75a79f76`. The defects
are in the checks. They do not establish a wrong result in a particular
uncorrupted binary.

* In `build/odd-fixture.after.ll` from `make odd-proof`, take the
  `odd_f16_1` signature and exchange the names of its first and third
  `half noundef` arguments. Leave the body unchanged. This is valid
  under `opt -passes=verify`. Arguments (1,2,3) give 7 instead of 5.
  The old `tests/llvm/odd.py` regex discarded the signature. The
  reflected statement from `lanes`, `reflect` and `statement` was
  byte-identical before and after the edit.
* `lake env lean --run tests/isa/X86ISA.lean` exited successfully on
  a blank line and reported zero kernels matched Zen 5. It also
  accepted `probe 1 0000 c3 00 00 00 aa` on its own. This instruction
  just returns, and `aa` is the initial output byte. Either case could
  suppress coverage, as could repeating a single valid line. A fresh
  `./build/x86-isa` capture on z had 206 records but only 134 distinct
  byte sequences. The old claim of 206 kernels counts observations.
* The ELF reader in `tools/check_readout_bindings.py` scans arbitrary
  byte offsets for `62 ?? ?? ?? 18/19 05 disp32` and permits data in
  any section. A review using a mocked section table accepted a
  return followed by such patterns targeting writable data. It also
  accepted swapping polynomial literals in the Lean source because
  it searched for substrings, ignoring their roles. The old test cannot
  justify the full binding claim in [the readout study](readout.md).

## What if a proof source disappears?

At `b3a3dce7` the audit checked only the direction from a local source
to an imported module. With already built objects, create an empty
`build/empty/AsIf` directory and run
`lake env bash -c 'cd build/empty && lean ../../tests/Audit.lean'`.
The standalone command exited zero. It audited compiled declarations
correctly but failed to notice there were no matching local sources.
This example bypasses Lake's build step. It does not demonstrate a
successful clean build after a deletion.

Now [the audit](../tests/Audit.lean) requires the root file and
compares local proof and imported module names in both directions.
`make proof-coverage` checks the normal build and rejects three
[mutated source trees](../tests/check_audit.py) with the same compiled
objects. Warning-as-error applies to both Lake and the audit invocation.
This check covers names. File freshness still depends on the build,
followed by fresh kernel replay. It does not cover source outside
the `AsIf` tree or independently evaluate theorem intent.

For generated BF16 proofs, `make bfone-replay` includes
[an environment audit](../tests/llvm/AuditBFOne.lean) of the four
generated modules. It checks the expected named declarations before
fresh replay. [The odd-precision reader](../tests/llvm/odd.py) binds
the output argument order, signature, attributes and input freezes
before elaborating the expressions. Its generated examples are
checked during elaboration only. A full `AsIf` replay does not
implicitly replay examples outside the import tree.

### Verifying that a compiler pass ran

For the native 2D/3D norm, cube root, exponential/logarithm and
activation samples, [the reader](../tests/llvm/native_check.py)
compares the C fixture's actual input and output IR before the normal
O3 pipeline. It checks the input call inventory, elimination per
function, guarded fallbacks where expected, and a driver completion
record. It submits empty and unchanged IR as controls. Replacing the
first guard by a constant initially escaped the check because the
binary32 branch form inlined its fallback. Mutations now cover both
inline guards and those retaining a call. These structural checks
cannot prove general equivalence. The separate grid tests check
numerical answers. The longer inherited native sweeps do not have
this per-function check.

## Testing the portable CPU assumption

At `63ec4e57` run `make build/scalar-isa` on z, then
`qemu-x86_64 -cpu qemu64,-lahf_lm build/scalar-isa` with QEMU user
11.1.2 from the pinned cross shell. This emitted zero rows and exited
132 (illegal instruction). The test used `sahf` to set two flags
before testing even the simplest scalar operations. That instruction
is optional in long mode. The unmodified binary on the Ryzen 9950X
emitted 1,024 rows, SHA-256
`7511938be4120371a1848cea5219ebaac9c8847c161c06890f566fe966d0b74b`.

Using `shr` to set CF from bit zero and ZF from the absence of
higher set bits reproduced that entire stream natively and under
the same emulated profile. `make scalar-isa` checks disassembly for
the original failure and verifies both the stream identity and
the Lean predictions. The emulation is a compatibility test.

## Object bytes versus loadable code

At `2f6b01fe` build `build/bf16-x86_64.o` and `build/test-cpu`.
With the ELF64 little-endian layout, change `.text`'s section type
at offset 4 of its section header from 1 to 8 (`SHT_NOBITS`). Keep
the bytes in the file. The function `tools/check_text.py:text` still
returned the 39 original symbol bytes. The section now designates
no file-backed code. Separately, changing its flags from 6 to 7,
or the relocatable object's file type to 2, also passed extraction.
On the linked executable, clearing `PF_X` on the code `PT_LOAD`
also left extraction unchanged. These experiments never launched
modified executables. They falsify the interpretation of the extracted
bytes as verified executable code on their own.

`make portable-objects` checks all literal kernel recipes against
the ELF symbol size and bytes, the architecture, executable nonwritable
`SHT_PROGBITS` and the corresponding Lean constant. It checks the
[literal argument lists](../tools/byte-bindings.txt) in
[the reader](../tools/portable_bytes.py) and
requires Lean to reject an altered byte. [The controls](../tools/test_text.py)
mutate copies and never execute them. Linked tests also require a unique
file-backed RX segment with matching virtual address and file offset.
These are consistency checks with LLVM's ELF reader and the pinned
toolchain. They do not model loading, dynamic dispatch or execution.
The mapped-symbol checks and physical instruction tests are separate.

At `d44d75b4` a second widening kernel brought the x86 count from 52
to 53. The portable reader still required 52. At `f3ddf60a` a clean
recipe list failed and deleting the first BF16 check restored the old
count. Even with the count updated, omitting a linked check or exchanging
two symbols passed the inventory step. The remaining equality or linked
check could still reject a wrong result. We now check the full mapping
even in the unit job. The proof job requires exactly one axiom-free Lean
report per generated equality. Its controls delete each recipe, alter its
object, duplicate the line, omit linked arguments where present and
corrupt the Lean reports. Separately, the Make graph check covers the
containing targets. A recipe template does not prove its invocation.

## A shader that never writes can appear exact

At `cb2c7bfb` compile `tests/kernels/vulkan_cbrt.c` with `clang`, the
root `FLAGS`, `-march=x86-64 -lvulkan -lm`. Run with `--software build`
on llvmpipe (LLVM 21.1.8, 256 bits). On the 262,144-word smoke input
the candidate differed from host `cbrtf` on zero words and the baseline
on 239,669. In private copies of the two assembled shaders:

* Delete the only `OpStore` in `cbrtf_base.spvasm`. Reassemble and
  validate for Vulkan 1.1. Now **both** shaders report zero errors
  and the program exits zero. The baseline inherits the first
  shader's output because they share the buffer.
* Restore the baseline and replace `%ziout = OpBitcast %u32 %zires`
  in `cbrtf_cr.spvasm` by `%ziout = OpCopyObject %u32 %u`. This
  forwards signaling NaNs including `0x7f800007`. Still zero candidate
  errors, because the reader accepted any NaN.

This is a failure of the measurement, independent of AVX-512 and
independent of how closely `cbrtf` approximates a mathematical oracle.
The smoke grid is not the benchmark workload. The benchmark prints
a fixed error rate and does not read back its own generated normal
inputs or the corresponding device-local results. The generated
interval with `base=0x3f800000` and `N=2^22` is [1,1.5), despite the
source comment. The CPU Vulkan device on z allows 65,535 groups in
X, insufficient for the 65,536-group timed and 262,144-group full
launches. The physical RADV device reports 4,294,967,295, sufficient
for both. No out-of-limit dispatch was attempted. See the Vulkan
[dispatch](https://docs.vulkan.org/refpages/latest/refpages/source/vkCmdDispatch.html)
and [timestamp](https://docs.vulkan.org/refpages/latest/refpages/source/VkQueueFamilyProperties.html)
requirements. Treat the inherited CLM-010 GPU error counts and
rates as historical observations pending independent checks.

## Readout activation correspondence

At `b864ed6b` the real pinned library and SmolLM2 BF16 header passed,
but `python3 -BO tools/check_readout_controls.py --lean` correctly
refused to count a negative test as successful. Swapping the zmm8
and zmm9 operands made Lean try to reduce the full numerical
implementation during `rfl`. The output included a deterministic
timeout alongside a type error. This is inconclusive as a control.

The equation now unfolds only the polynomial and its register
literals before matching at reducible transparency. The same swap
fails at the coefficient pair without a timeout. A clean positive
elaboration is required first. The [ELF tests](../tools/check_readout_controls.py)
also change branches, mappings, symbols, relocations and literal
words in memory. These checks require the pinned library, outside
hosted coverage. See [the scoped claim](readout.md).

### Physical result for CLM-010

`4cda32421e2eb86d69bb6c2378e95d316a70cd12` contains the improved verifier
and the inherited shader instructions. Only a comment in the candidate
shader changed since `75a79f76`. On z with Clang 23.1.5 I ran
`make gpu-cbrt-soft` and `build/test-vulkan-cbrt --nonfinite build`
with the RADV ICD and then the same command with `--software` and
the llvmpipe ICD. I also ran the unmodified smoke grid on hardware.
The verifier executable SHA-256 was
`770b20a61c6675a0a0790ce3dfe68991414137e6727b5dfdd2daba26a8f4848f`.
SPIR-V SHA-256 was
`1193ac4b72166625a5cc7cf6c96120e3556f5677a8f00ba77f430aad962d32f7`
(candidate) and
`1b5abc2168fe0336f97e0404dcecb4c795280fbd238799f72ee1aea7a05df6a7`
(control).

| Mesa 26.3.1, shader | Smoke mismatches / 262,144 | Nonfinite mismatches / 16,777,216 | Signaling inputs returned unchanged |
|---|---:|---:|---:|
| AMD RADV 1002:13c0, cbrtf_cr | 511 | 8,388,606 | 8,388,606 |
| AMD RADV 1002:13c0, cbrtf_base | 240,926 | 8,388,606 | 8,388,606 |
| llvmpipe LLVM 21.1.8, cbrtf_cr | 0 | 0 | 0 |
| llvmpipe LLVM 21.1.8, cbrtf_base | 239,669 | 0 | 0 |

Two aligned runs start at `0x7f800000` and `0xff800000`. Each contains
one infinity and all 8,388,607 nonzero fractions. On AMD the first
failure was `0x7f800001 → 0x7f800001`. Both signs and all nonzero
signaling payloads failed. Neither backend changed the input sign
or the low 22 payload bits on this experiment. The shader used
`x+x` to quiet NaNs. With process-local `MESA_SHADER_CACHE_DISABLE=true`
and `RADV_DEBUG=shaders`, the driver disassembly includes a multiply
by two (`100402f4`, `v_mul_f32_e32 v2, 2.0, v1`) followed by a
conditional select. The [RDNA 2 ISA manual](https://www.amd.com/content/dam/amd/en/documents/radeon-tech-docs/instruction-set-architectures/rdna2-shader-instruction-set-architecture.pdf)
describes signaling-NaN behavior under the IEEE mode bit. I did
not capture that mode register. These observations establish the
returned words on this driver, not a rule for all AMD devices.

The stronger contract requires quiet NaN, arbitrary sign and payload,
exact signed zero and infinity, and nearest-even finite answers.
The historical reader accepted any NaN. The old zero count cannot
establish a quiet-NaN or payload-preserving result. Use the
[integer predicate](../kernels/cuda/root_check.h) and
[shader mutations](../tests/oracle/cube_controls.py) for current checks.
The predicate does not call a host cube root or the candidate shader.
`make root-mpfr` checks its behavior on a separate set of inputs.

### Corrected Vulkan cube root

At `279ab74327a148124e3e1bd169bc8038dcc6d6e2` both shaders set
the quiet bit with integer OR. The approximate control also keeps
the argument of Log2 positive, decomposing subnormals into an integer
mantissa and exponent. The control changed, so its old error count
and timings do not apply. `make gpu-cbrt-soft gpu-cbrt-special`
passed on z. Smoke mismatch counts were 0 and 239,651 on llvmpipe,
0 and 240,391 on AMD. Both drivers passed both complete nonfinite runs.

On the same physical AMD GPU and Mesa driver, `make gpu-cbrt-all`
submitted 256 contiguous ranges per shader, 2²⁴ words each, with
fresh output poison and host midpoint checks on every submission.
The results on 2026-12-21 UTC were

| Shader | Mismatches / 2³² | First mismatch | NaNs checked | Sign or low payload changes | Signaling outputs on NaN inputs |
|---|---:|---|---:|---:|---:|
| candidate | 0 | none | 16,777,214 | 0 | 0 |
| control | 3,946,393,628 | `00000001 → 26a1450e` | 16,777,214 | 0 | 0 |

The gate requires a quiet NaN. The two final columns are additional
observations. SHA-256 of the Clang 23.1.5 verifier was
`6f17378560403dc031a9516e783f448d9c20a44793db61d9cc0a03fb7c693211`.
The candidate SPIR-V was
`32857aad7c1e664f56a955ed156b87d57803ba6973338e7232042d76a1a1a5fc`
and the control was
`b11089f1219b167030bc88064192079d24037d4366e25ac6e353a6066efde498`.
The verifier and modules were built at that revision and reused
during unrelated model and CI work. This checks this compiled
pipeline, including input generation and readback. It leaves the
general rounding proof, other drivers, flags and controlled throughput
open. The control has a weaker numerical contract.

## Incomplete Vulkan model batches

At `279ab743` with the ordinary (non-strict) shaders on llvmpipe
LLVM 21.1.8, `LP_NUM_THREADS=1`, I reproduced four successful checks
with missing work. I used baseline x86-64 Clang and the normal
Vulkan recipes on private copies. None of these modified runs is
performance evidence.

* In `build/llm_softmax_pow2.spv.s`, after the regular include
  expansion, replace `OpULessThan %bool %row %batch` with
  `OpULessThan %bool %row %u1`, reassemble and validate. Only the
  first row runs. Both reported row-zero hashes are `5c53b4e5dc8cbbfc`
  and the test reports success at B=64.
* In `vulkan_llm_transformer.c` change the last `ds_wlm` dispatch
  from `VOCAB / 32, B` to `VOCAB / 32, 1`. The host checks only
  row-zero logits plus a separate digest of all hidden states. Its
  success message survives omitting the remaining 15 logit rows.
* In that same driver and, separately, `vulkan_llm_q4_q8.c`, remove
  only the `vkQueueSubmit` between the two timestamp reads. Both
  still report success and print rates. They check the warmup's
  words after the empty timed interval.

These omissions can pass even on a reliable, deterministic device.
For previously reported numbers the actual presence of the omitted
work needs fresh evidence. No failure was injected into the hardware.

At `01080fc9` I ran the [model controls](../tests/kernels/vulkan_llm_controls.py)
and the three software tests with `LP_NUM_THREADS=1`. All eleven
mutations failed for the expected reasons. The unmodified tests passed
on llvmpipe, on RADV and on RADV with `AS_IF_VK_STRICT=1` and the
`.strict.spv` modules. The hardware and driver configuration was the
same as in the cube-root test. On each run I checked these word counts
against the scalar routines before accepting the digest summaries.

| Largest batch | Outputs checked | All-row digest |
|---|---|---|
| Softmax B=64 | 131,072 | `bd715c6e904a2dcb` |
| Transformer B=16 | 8,192 hidden, 4,096 logits, 16 token selections | `f1b188410e6452ba` and `128667f1eebdc7ce` |
| Quantized dot B=16 | 16,384 | `ec11f24217704240` |

Each test also checks B=1. The transformer and dot drivers refresh
the poison and compare the words after each of two submissions.
Softmax checks a single submission per batch size. The references
share model definitions, coefficients and arithmetic choices with
the shaders. These tests target execution, indexing and implementation
agreement. They do not certify the real-valued functions.

### Autoregressive readback before correction

At `01080fc9` I also tested the autoregressive driver on llvmpipe
with clocks disabled. Each of these independent shader mutations
passed all four retained digest checks.

* Write `1.0f` into V[64] during step 0. This future value should
  still be zero. The next step overwrites it.
* Toggle the least significant bit of logit 255 on the vocabulary
  projection. The first value changes from `c05ed0ba` to `c05ed0bb`.
  Checking the selected index alone hides the corruption.

The unchanged summaries were `4050217ca0ebf835` (token stream),
`6e41335a2ea4611c` (keys), `868c1ccd8f8dcd32` (values) and
`76f5bb48cd7f2ddd` (last hidden vector).

## Missing measurements and reader executions

At `c1695b51` the synthetic clock from
[the trial unit tests](../benchmarks/test_trial.py) can report an
arbitrary paired advantage for an incomplete implementation. Use
seven output bytes `00 01 02 03 04 05 06`. Make both single-call
preflight checks write them. Thereafter let the first arm always
write all seven, and the second arm return immediately or write
only the first six. Set the clocks to `100000 * reps` and `reps`.
The harness accepts both experiments, reporting a factor of 100,000
on all nine exploratory blocks. The first result remains in the
buffer through calibration, warmup and random arm order. A similar
omission of repetitions inside a call can survive even if that call
writes the correct result once. The times here are invented inputs
to a falsification test. The experiment identifies a weakness in
the original verification, without establishing that any prior
benchmark actually omitted work.

At `01080fc9` take an in-memory copy of the Makefile with only
the first command retained under each `evidence-*` target. The old
`graph`, `plan` and `validate` in [tools/ci.py](../tools/ci.py)
accept the output of `make -f - -n --trace -j2 -k
--output-sync=target evidence` with the new Makefile on stdin.
Seven of eighteen commands remain, and no reader ran. Removing only
`tools/replay_radv.py --record-only` also passes. The normal driver
clears inherited Make flags. That protects against accidental dry
runs but leaves deletion of individual recipe lines undetected.
Similarly, deleting the entire `TierTests` class before discovery
leaves one `test_ci` test, enough to satisfy the old module check.

The older first-study evidence reader accepted `libraries = {}`
in the Smol manifest. Reproduce in memory by loading
`benchmarks/evidence/smol.tar.gz`, changing that one field in
`manifest.json` and calling `record.validate` then
`evidence.check_suite` on the result. This drops all six library
records. The [replacement reader](../benchmarks/evidence.py)
pins the archived build maps, input and output digests and study plan.
It cannot reconstruct live linkage from a recording.

## Exp and log before the new comparison study

At `c1695b51`, run `make gpu-explog-soft` with the llvmpipe ICD on z.
Delete `OpStore %out %acc` from `explog_gpu_base.spvasm`, then reassemble
and validate that module with the original Vulkan 1.1 commands.
Rerunning the old executable changed the approximate error count
from one to zero on 65,536 queries, using the previous shader's result.
Replacing the same store's value with `%u0` also exited zero, despite
65,532 discrepancies.

This was also an invalid test of the approximation on negative
arguments. For example, `x[0]−x[63]` in the smoke fixture is −3.875.
The control evaluates GLSL Log before deciding whether its result
passes an ordered comparison. The 262,144-query timing array gives
8,401,804 negative and 340 zero differences. It has SHA-256
`088552f831164055424a6e29159ae5b6387f5ed6cd045f1be23647eb87fdf9fa`
as little-endian binary32. The historical timings used this different
workload without reading back its outputs.

## When every matrix has the same values

At `12c0c4c9` the NVFP4 work check filled every packed buffer
before testing the pack-and-multiply arm. It also repeated identical
weights across the 64 streaming matrices. On z the [C mutation
reproducer](../benchmarks/nv_q8_omissions.py) passed the same
unmeasured preflight separately with the pack call, the raw matrix
advance or the packed matrix advance removed. To replay in the
commit adding the reproducer, run `make nv-q8-bench` then
`OMP_NUM_THREADS=1 python3 -BO benchmarks/nv_q8_omissions.py --expect-gap`.
The synthetic fixture uses a 64-element input and 2304 rows.

The two archived libraries still contain the pack call and matrix
advances. For example, `build/nvq.so` (SHA-256 starting `2684d4fa22ef`)
calls `pack_matrix` at offset `0x2048` inside the outer loop. The ggml
wrapper advances its weight pointer at `0x137e` and the tiled x86 arm
at `0x1cc0`. Checking the original object code and fixing the detection
gap are separate tasks. The primary reused-matrix comparison needs
neither an in-loop packing call nor a second matrix.

The follow-up preflight complements every packed byte before the
packing control. It rotates whole tiles so that all 64 outputs must
differ. It restores the original buffers for measurement. This check
passed against **both original shared-object hashes** after the study
and rejected all three omissions. Run the same mutation command
without `--expect-gap`. It checks a single invocation separately from
timing. It cannot authenticate repetition counts in an arbitrary
binary. The [portable controls](../benchmarks/test_nv_q8_work.py)
exercise this distinction with synthetic buffers.

## Two clocks for the same monitoring window

The [first NVFP4 comparison](../benchmarks/evidence/nvq.rejected1.tar.gz)
at `2f87690f` was excluded. The fifth interval lasted 499,966,986 ns.
The sampler checked for a half-second interval before reading CPU
counters and recorded the scheduler timestamp after reading them. A
slower previous read made the saved interval shorter than required.
The final sample could cross the same threshold after the last
window check and leave at least 500 ms unaccounted for by the
disjoint intervals. The replay gate was right to reject the archive.

The boundary cases in [test_trial.py](../benchmarks/test_trial.py)
reproduce both failures. The archive has SHA-256
`821e1a16ed4d62f7ffaed01ed1394f958e1a18cc490c51ca4247c8e9a7d648b6`.
It supplies no speed estimate.

The sampler now admits windows by their recorded timestamps. The
final scheduler and CPU readings also close the last full window.
The minimum interval and activity thresholds are unchanged.

## When a timing cannot fit in the session

At `b9477d08`, loading `benchmarks/evidence/smol.tar.gz` with
`record.load` and changing the unique `48179088` in block 25 of
`smol-prefill64-decode0-stock-vs-as_if_bf16_row-s11.csv` to
`48179088000` left the recorded median, bootstrap limits and data
checks intact. The 48-second observation exceeds even the loose upper
bound from the two UTC timestamps, 15:11:21 to 15:11:40 on December
18. Another injected copy set each baseline to 1000 times its paired
candidate. Recomputing its summaries yielded a passing 1000× median
and 1,393.52944 seconds of baseline time. The stored median is 1.002×
rounded. Neither mutation was present in the original archive.

Other accepted mutations prepended a second `candidate_ns` column
filled with −1, or kept just one activity window and the two counters
for CPU 11 and its sibling. [Replay the regressions](../benchmarks/test_record.py)
with `make bench-test`. The [reader](../benchmarks/record.py) now checks
column identity and cardinality before constructing dictionaries, canonical
positive times, actual CPU coverage, missing scheduler intervals and the
sum of both clocks across every paired block. For old records without
scheduler times, the UTC bound includes up to one second of timestamp
truncation. They also have to account for the cumulative ticks in the
disjoint windows and the sub-half-second tail. Historical trials used
32 logical CPUs on z. New sessions record their own processor list.

All 143 paired archives at that revision pass those checks. The 33
without thread wait data cannot establish absence of scheduler contention.
The original protocol also did not use the later 80 ms per-CPU time
consistency check. Neither a plausibility test nor a reviewed digest
authenticates a claimed measurement.

## A target trace is insufficient

At `4186d16b`, replacing `bench-test` with `@:` kept a zero status
and the expected Make trace. Using `-false` did too, with an ignored
error. Deleting just the second command of `oracle-scalar-regression`
left the unrelated exp2 control running. The old receipts did not
require the scalar comparison. Removing the proof coverage gate and
substituting assembly preserved the old prerequisite count. Removing
`test_damage` from `tests/inference/test_joint.py` still ran a passing
suite. These are synthetic changes. They do not show that the original
runs skipped the tests.

The [runner](../tools/ci.py) now reads the GNU Make database and
walks phony dependencies from each root, including order-only
preparation and nested checks. The [reviewed list](../tools/ci-targets.txt)
records each reachable phony target with the digest of its prerequisites
and the digest of its unexpanded recipe, or a dash for no recipe.
Changes require a review of the underlying Make edits, including
replacement commands even when the target name stays the same.
Inspect a proposed update on Linux x86-64 with the pinned tools.

```sh
python3 -BO tools/portable_bytes.py --list | diff -u tools/byte-bindings.txt -
python3 -BO tools/ci.py inventory | diff -u tools/ci-targets.txt -
```

A run needs one trace per required recipe, a successful process exit
and no ignored Make error. Key driver outputs are checked under their
own target, including both oracle drivers, the generated certificate
audits and the [unit test gate](../benchmarks/unit.py). The unit job
also runs on hosts without AVX-512. The sweep coverage and sampling
ledger suites have explicit test identities. [Negative controls](../benchmarks/test_ci.py)
exercise removed dependencies, inner commands, routine failure and
misattributed output. Expanded variable values, the full graph of
ordinary file targets and every internal branch of each test are
outside the recipe checks. A pinned command can still execute a
defective test.

### System Make on the unit runner

At `1fbd71b2`, `python3 -BOu tools/ci.py unit` ran every test but
rejected the final trace on GNU Make 4.3. Reproduced on z using the
Ubuntu 24.04 amd64 executable from `make 4.3-4.1build2`, package SHA-256
`1fe6a815b56c7b6e9ce4086a363f09444bbd0a0d30e230c453d0b78e44b57a99`.
The unit job uses the system Make. Compare `LC_ALL=C make --trace -n bench-test`
under that version and the pinned 4.4.1. For this phony target without
prerequisites the former reports `target 'bench-test' does not exist`
and the latter reports `update target 'bench-test' due to: target is .PHONY`.
The reader accepts both complete records. The same driver and completion
checks apply to both. Both unit invocations passed locally after the
change. This did not execute the hosted workflow.

### Strict inference shader substitution

At `242bea2d` remove `--strict` from the
[shader pattern rule](../kernels/targets.mk) and force a rebuild with
`make -B llm-spirv-strict`. The CI graph still matches, because the
change is in a file recipe. Equivalently, copy each ordinary module
over its `.strict.spv` sibling after building both. On z the old
recipe accepted all nine valid ordinary binaries under strict names.
The filenames and generic Vulkan validity did not establish the presence
of strict rounding and denormal controls. This is a control failure.
It does not show that earlier unmodified runs used the wrong files.

Now [the portable test](../tests/inference/strict_modules.py) validates
the exact path list and each assembled module. It checks three FP32
modes on the compute entry, capabilities, extensions, fused operations
and contraction decorations. It reverses only the allowed changes to
ordinary code, then requires byte equality with an independently
assembled copy of the current sources. Round-tripping disassembly must
retain all bytes. This depends on the pinned SPIR-V tools, stable IDs
and unoptimized binaries. Controls include valid ordinary shaders,
removed modes, a lost decoration, an unfused site and a changed
arithmetic operation with the same site counts. The
[physical Make targets](../tests/inference/targets.mk) also require
this test. It assumes stable files between the check and the load.
Standalone C invocations bypass the Make gate. Driver lowering and
arithmetic on the device need separate evidence.

## NVFP4 paths omitted from apparently complete runs

On z at `96eae90a0fd182f02e2d51d3b8b1f71a627a1838` the
[Q8 driver](../tests/inference/nv_q8.c) printed the same direct-mode
success message and fixture hash after both direct calls were disabled.
Only the packed results reached Python. The scale count belonged to
the packed loop. The optional replay with the 82,944 captured pairs
of output words also accepted the omission.

The separate [NVFP4 matrix test](../tests/inference/nv_matrix.c)
accepted a loop restricted to automatic dispatch, one that omitted
the optional integer results, and a write through a rejected length.
For the last control insert `if (out && w->rows != n && path ==
ASIF_NV_AUTO) out[0] = 23.0f;` immediately before the argument checks
in `asif_nv_matvec`. The next valid automatic call overwrote the evidence.
All three controls retained the original selection hash. The old float
sentinel −37 was absent from the fixtures but is a legal output.

To reproduce the omissions at that revision on a Linux host with
x86-64-v4, F16C, AVX-512 VNNI and VBMI, run in the pinned shell.

```sh
mkdir -p build
flags=(-std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off
       -fno-lto -Ikernels -Itests/inference -march=x86-64-v4 -mavx512vnni -DNV_NATIVE)
sed -e 's/if (m == ASIF_NV_X86_8)/if (m == -1)/' \
    -e 's/direct_scale(h, half);/if (h == 31744) direct_scale(h, half);/' \
    tests/inference/nv_q8.c >build/omit-q8.c
clang "${flags[@]}" -mavx512vbmi -mf16c -D_GNU_SOURCE -DNV_DIRECT \
    build/omit-q8.c -lm -o build/omit-q8
python3 -BO tests/inference/inkling/test_q8.py direct build/omit-q8
for edit in 's/path <= ASIF_NV_WIDE + 1/path <= ASIF_NV_AUTO/' \
            's/raw = 0; raw <= 1/raw = 0; raw <= 0/'; do
    sed "$edit" tests/inference/nv_matrix.c >build/omit-path.c
    clang "${flags[@]}" build/omit-path.c -o build/omit-path
    python3 -BO tests/inference/test_nv_matrix.py vnni build/omit-path
done
```

These are failures of test sensitivity. The unmodified sources contain
the calls. The experiment does not establish an omission in a historical
binary. Neither a fixture hash nor matching packed results establish
that an additional kernel executed.

A second mutation against that same revision assigns the word
`0x7fc00001` to `out[0]` when `out && w->rows != n` on entry to
`asif_nv_q8_matvec`. The VNNI reader accepted the changed payload
because the new word still passed `isnan`. These rejection tests
require no writes, a stronger condition than preserving the class NaN.

The corrected Q8 protocol sends each direct path's complete results
for both address placements to [the external reader](../tests/inference/inkling/test_q8.py).
It counts actual expanded positions inside the scale check. The reader
rejects the old binary and truncated, repeated or changed output. The
matrix driver records which path and integer-output combinations ran
and produced checked results. It initializes each word to the bitwise
complement of its answer. Both drivers compare bytes immediately after
rejected calls. This detects changed storage, leaving writes of the same
bits outside the claim.

The corrected drivers passed on z with Clang 23.1.5, GCC 16.2 and
the Clang sanitizer build, including the [matrix mutations](../tests/inference/nv_mutations.py)
and a separate Clang replay of the captured Apple and AMD answers.
These checks observe requests and results. They do not identify the
instructions used to produce a result.

## Floating-point controls can miss the computation

The first [shifted-scale endpoint test](../tests/inference/nv_scale_check.h)
is a negative control for checking the emitted instructions. To reproduce
at `1c6a0dcc84bcb51320ef30aac06fd7fec7b4e1ff`, run the following on z.

```sh
make -j1 build/nvq8-direct build/nvq8-direct-gcc
for binary in build/nvq8-direct build/nvq8-direct-gcc; do
    "$binary" shifted
    objdump -d -Mintel --no-show-raw-insn "$binary" |
        sed -n '/^[[:xdigit:]]* <scale_one[^>]*>:/,/^$/p'
done
```

Both binaries reported 3,072 passing results. The test set MXCSR,
calculated three outputs, read MXCSR, restored the incoming value, and
only then compared the results. On the emitted fall-through path Clang
23.1.5 restored MXCSR at 0x4582 before either half conversion at
0x4614 and 0x462f. GCC 16.2 called the matrix function at 0x60be
inside the interval but restored MXCSR at 0x60d2 before both row
computations. These addresses refer to the linked executables on z.
Even `noinline` on the enclosing test, `-fno-fast-math` and
`-ffp-contract=off` together did not establish the required execution
order. Discard the non-default-mode and exception observations from
this test at this revision. The independently invoked full dot and
scale-pair checks use the default environment.

The corrected harness calls the shifted kernels and a mode-sensitive
control through [separate external functions](../tests/inference/nv_scale_probe.c)
without LTO. The control multiplies the least normal by one half and
the resulting subnormal (supplied independently) by two. In these
x86 configurations the first product tests FTZ and the second tests
DAZ. Each combination of group, lane and signed zero or unit code
must see all four modes. The caller also checks for unexpected invalid
status. Other exception flags are outside the contract.

`make nvfp4-scope` inspects the two optimized x86 executables without
running them. [The reader](../tests/inference/inkling/scale_scope.py)
requires the expected calls in order between the control write and status
read, checks the conversion, dot and FMA inventory, and rejects a
missing call. This joined the Linux portable tier. It checks a pinned
instruction pattern, leaving dataflow, branches in the callees and ABI
correctness to separate tests. `make nvfp4-direct` also runs the two
optimized binaries and a sanitizer build on the required CPU. A
[mutation](../tests/inference/inkling/nv_scale_mutations.py) moves one
calculation outside the interval. All its result bits still match but
inspection rejects it. Repeating the default mode and changing the
control product independently fail the runtime checks. The sanitizer
build supplies runtime coverage only.

GCC 16.2 preserved two local definitions named
`asif_nv_scale_matrix.constprop.0` after linking the grouped variant.
One comes from each translation unit. The initial inspection script
keyed definitions by name and rejected this valid program. To reproduce
with the grouped variant at `59d1f095`, run

```sh
make -j1 build/nvq8-direct build/nvq8-direct-gcc
jj file show -r 3e7d9211 tests/inference/inkling/scale_scope.py >build/name-only.py
python3 -BO build/name-only.py objects
objdump -d -Mintel --no-show-raw-insn build/nvq8-direct-gcc |
    grep -E '(<asif_nv_scale_matrix.constprop.0>:|jmp.*<asif_nv_scale_matrix.constprop.0>)'
```

On z the addresses were 0x68c0 and 0x7040. The probe tail-called
0x7040. Picking the first match would inspect the other body.

The corrected reader indexes disassembly by address and checks the
label on every direct call or followed tail jump. It then checks the
instruction inventory in the body selected by that address.

The grouped call now receives four different scale codes at the
selected position. For unit magnitudes its four answers have distinct
bits even at the smallest scales. Reusing row zero's factor for all
four rows passes a constant-row comparison and fails this test.
The extended run checks 8,192 result words per build, including the
four grouped outputs and the separate row interleave.

## Raw dot comparisons need an explicit role

At `b7c15a42` the [work check](../benchmarks/nv_q8.py) decided
which pointer to replace with zero weights by matching the routine
name. In [the substitution test](../benchmarks/test_nv_q8_work.py)
give the stub `("newraw", 1)`. It reads the packed pointer instead
of the raw one. The reader detected this with the name `raw` and
accepted it with `newraw`, even with four different rotations.
Unregistered names received both correct matrices.

The same driver chose the reference accumulation order from the
baseline alone. Comparing `raw` and `lift` on a single nonzero product
per row is enough to hide that they implement different orders. The
output bits agree in this case. The archived schedules used registered
names and matched orders. These are holes in admitting *new*
implementations and schedules.

Each arm now declares a matrix interface and oracle index. The driver
requires both declarations to select the same oracle before calling
either function. The [unit tests](../benchmarks/test_nv_q8_work.py)
include unknown names, missing packing writes, duplicate copies in the
stream and mismatched orders. The [native omission controls](../benchmarks/nv_q8_omissions.py)
also exercise the actual wrappers with and without injected changes.

## Position coverage and paired byte timings

The twelve synthetic cancellations in the [scale plan](../benchmarks/q8-scale-plan.md)
varied the sign and sequence of two groups. All put the odd term
in the same x86 accumulator. [The follow-up](../tests/inference/inkling/test_positions.py)
now checks every accumulator and ordered pair of positions within a
group. The expected residual comes from the known integer tie and its
exponent. The decoder independently computes both trees. Each driver
must return all row words, including both address placements for each
of the ten direct variants. `nvfp4-portable` and `nvfp4-vnni` have
separate required output lines so a missing invocation fails that
tier. `nvfp4-direct` also tests Clang, GCC and the sanitizer build.

The portable `byte-lookup-llvm` job checks the word mapping on generated
IR and the kernel instruction counts. `nv-byte-objects` verifies linked
objects without executing VBMI. `byte-lookup-native` and `nv-byte-native`
require the target ISA. The [timing mutations](../benchmarks/test_nv_q8_evidence.py)
substitute the other tree in both a manifest and CSV, remove an
identical-code control, and relabel rejected sessions. The [reader](../benchmarks/nv_q8_evidence.py)
checks both the excluded records and the successful schedule. A clean
evidence run verifies the rejection decisions. It supplies no performance
evidence for the [excluded raw stream](byte-lookup.md#a-separate-unresolved-prefetch-experiment).

A failure can itself be a false positive. Adding the stream variants
changed how many results preceded an omission. A stale expected length
then rejected the intended negative control. The [mutation reader](../tests/inference/inkling/nv_scale_mutations.py)
checks the exact output prefix for each fault along with the exit code
and diagnostic. Omitting the last direct function must leave nine
complete x86 results per placement before the coverage check fails.
