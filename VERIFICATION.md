# What each check shows

A result here usually rests on several kinds of evidence. Each answers one
question and leaves others open. The [claim register](docs/claim-register.md)
says which kinds support which claim. The [run guide](docs/running.md) has
every command.

| Evidence | It shows | It does not show |
| --- | --- | --- |
| Lean theorem | The statement holds for its model, under its hypotheses | That the model matches the hardware, or that a compiler emits the modeled code |
| Byte check | The assembled and linked bytes equal the ones in the theorem | What another build or a driver would produce |
| Exhaustive sweep | The run visited the stated input domain. The comparator determines what agreement means. | That a checksum establishes pointwise equality, or that other builds, placements or modes behave the same way |
| Differential or sampled run | Agreement on those inputs | Agreement elsewhere |
| Emulated run | The code works on that emulator | How physical hardware behaves |
| Paired timing | The ratio on one machine, build and input set | Speed elsewhere, or in an application |

A timeout is unknown. Give no credit for a skipped check. Separate a past
report from a retained record and a fresh execution. Read a theorem's
hypotheses before relying on its name.

## Reviewing a finding

Start with the [claim register](docs/claim-register.md) and the
[coverage index](docs/claim-coverage.md). A reviewer should be able to name
the exact piece of software each result concerns. A proof of an algorithm,
a check of a binary and a measurement of a workload are separate findings
until the evidence connects them.

Name the [observation](docs/methodology.md) first. What information
is available, when is it available and which executions remain possible?
Check that the actual input is among them. For a claim that a rule is
optimal, look for a matching lower bound with the same information,
admissible inputs and cost. A pair of impossible executions can expose
a conservative guard without refuting the proposed implementation.

Inspect one finding, check the effect of an edit, or replay an archive.

```sh
python3 -BO tools/claims.py --show 124c
python3 -BO tools/claims.py --inputs 124c | sha256sum --check
python3 -BO tools/claims.py --affected tests/llvm/bfone_recount.c
python3 -BO tools/claims.py --impact AsIf/Semantics/Observation.lean
python3 -BO tools/claims.py --impact tests/observations/trace_mean.py
python3 -BO tools/claims.py --impact tests/sweep_threads.h
python3 -BO tools/claims.py --readers
python3 -BO tools/claims.py --replay 008d
```

`--affected` lists direct references including assigned reader scripts.
`--impact` adds one shortest path from each indirectly affected
finding's cited sources to a changed file or directory.
For instance, a change to the mean trace reader leads back to CLM-124c.
Read its challenge with `--show 124c` and compare executable traces again
with `make observations`. The worker header links the second math
reference, vector sweeps and several other studies to the same thread
completion check.

`--inputs` lists the current SHA-256 and path of each file that contributes
to a finding's digest. The pipeline above checks those files against the
current snapshot. Compare with the saved inventory using `make claim-review`.
A change to a shared input can affect many otherwise unchanged statements.

The [source scan](tools/review_sources.py) follows imports in both Lean
libraries, static Python imports and quoted native includes. It recognizes
[the leaf table](tools/leaf-contracts.txt) as a list of assembly and Lean
sources. Python searches include the script directory, checkout root and
explicit extra roots scoped to particular drivers. For quoted includes it
tries siblings first, then matching suffixes, including ambiguous matches.
It never builds or executes those sources. Unused imports and inactive
branches can appear. Macros, generated headers, data read by name,
custom loaders and external files can introduce other dependencies. Check
the actual build, statements and call sites before deciding what to rerun.

`--readers` lists findings with offline checks. In the last example,
`--replay` first verifies the review index and the
[archive inventory](benchmarks/archives.sha256). It runs the BF16 reader
and the second-session reader. Both have to exit successfully and reproduce
the complete recorded output. The [commands](tools/evidence.sha256) come
from the same reviewed list as the CI evidence job. The tool never runs a
command from Markdown.

Every timing marked **Measured** requires a linked measurement record and
an assigned reader. A shared reader can check a family of archives. Inspect
its inputs and computations to tell which parts of a claim it tests.
Replaying a timing does not rerun a kernel. Reading a solver log cannot
resolve its unknowns. For exploratory timings without retained data, see
the limits under `--show`.

### What to record

| Question | Minimum evidence | Try to make it fail |
| --- | --- | --- |
| What must stay the same? | Inputs, observable outputs, rounding, exceptional values, aliasing, bounds, concurrency and permitted differences | Construct an input on either side of a boundary. Show a real input satisfies the hypotheses. |
| What did the theorem establish? | Statement, hypotheses, module, trusted definitions, axiom audit and replay command | Derive an answer independently. Weaken a guard or change a constant and check that the intended conclusion fails. |
| Does it cover the implementation? | Name the modeled algorithm, translated source, IR or decoded bytes. List unchecked translation, undefined behavior, memory, ABI and library assumptions. | Change a call target, stride, tail, operand order or rounding mode. Verify the control builds and reaches the check. |
| What ran? | Record build, flags, executable identity, selected function, device and tested inputs. Compare with a reference that does not share the likely fault. | Force a fallback, change the dispatcher or omit an input block. Check coverage as well as outputs. |
| What got faster? | Follow the [benchmark protocol](benchmarks/README.md). Preserve raw data, losses and exclusions. Report the application and kernel separately. | Try short inputs, streaming data and the worst fallback rate. Recompute results from raw measurements independently. |
| What is new? | Cite the closest prior implementation or result, its date and the extra property established here. | Look for the same method under another name and for an existing upstream report. |

Record a gap when a relevant layer is missing. A pure mathematical statement
needs no timing. A counterexample needs a reproducer and a precise account of
what it refutes. A timeout, a skipped input or a tool that stopped before
checking the changed code leaves the question open. Keep the smallest failing
case and the unchanged control.

### Connecting a proof to a timing

For a claim that the **timed implementation** is proved, retain all of the
following together in the study and its archive.

1. Identify the theorem, its assumptions and the byte range it covers. Check
   that the workload satisfies those assumptions, including memory layout,
   numeric mode and the caller's obligations.
2. Extract that range from the linked program used by the timer. Record the
   executable digest, symbol or offset, length, instruction bytes, referenced
   constants and relocations. Compare with the theorem input. A source revision
   or a matching function name alone leaves this step open.
3. Trace dispatch on the measured workload. Cover inlined copies, tails, slow
   paths and fallback calls, or restrict the statement to the paths covered.
   Document how the trace relates to the timed build and how instrumentation
   could affect selection.
4. Require a negative control for both links. A changed instruction must break
   the byte comparison. Selecting a different implementation must break the
   path check even when the output still matches.
5. Recheck the same inputs on the named hardware and replay the statistics.
   Keep NaN conventions, error flags and untested devices visible.

For example, [the ordered loop](docs/ordered-llvm.md) records the digest of
`normalize_rows` and reproduces the timed objects. The theorem about the
[guard](AsIf/Optimizations/OrderedStripes.lean) concerns sums. It does not
establish the behavior of that executable. An independent reviewer should
be able to identify this gap before quoting a speedup.

### Closing and reopening a review

Freeze the revision. Have a second reader check the statement and the trusted
assumptions independently of the author. Record the revision, commands,
evidence paths, observed failures and verdict in the study. Say which claim
survives, which needs a narrower scope or which remains open. Preserve
withdrawals. A repeated run of the author's script alone checks reproducibility.

For each new or changed claim, update the register and its own row in the
coverage index. Identify the observable and give one specific way to challenge
the result. Link the study and at least one concrete artifact such as a
theorem, test or archive. Review related claims when a shared model, compiler, dispatch rule,
reference, archive or measurement plan changes. Include a page without an
accepted claim in the index with its current limits.

Run `make claim-review`. To inspect changed entries without overwriting the
previous inventory, run

```sh
python3 -B tools/claims.py --inventory | diff -u tools/claims.sha256 -
```

After checking the affected statements, evidence and review questions, save
the reviewed output to [the inventory](tools/claims.sha256) alongside the
corresponding change. Run `make claim-review` again. The unit job runs the
same check and tests it on damaged inputs.

The inventory detects edits to the register rows, classifications, challenges,
linked evidence files, assigned readers and the local dependencies found
by the source scan. It also covers the arguments and expected outputs of
those readers. A separate `POLICY` entry covers the
register and index outside individual rows, [shared method](docs/methodology.md),
this review procedure, the [benchmark protocol](benchmarks/README.md),
[trial runner](benchmarks/trial.py) and the [shared archive check](benchmarks/archives.py)
with its inventory, command and expected output. Adding an unrelated
archive changes that shared entry. A change to a cited file or assigned
reader also marks each dependent finding. Both checks must pass before
replay. When the shared entry changes, check which claims rely on the
changed convention. A digest cannot check the truth of prose, infer
a call graph or grant independent approval. Each study must still check the actual
inputs of the build or run. A new classification that claims a proved
timed path needs a check of the actual artifacts above before the index can
accept it.

## One example from end to end

Take the binary32 word `0x00010000`. Under the [BF16 contract](docs/bf16.md)
its high half survives as `0x0001`. A conversion that flushes it to zero
breaks the contract, although the error is tiny.

| Question | Answer |
| --- | --- |
| What is the contract? | All binary32 words, nearest rounding with ties to even, including subnormals, signed zeros and infinities. A NaN is quieted and keeps its sign and high payload bits. Exception flags are not covered. |
| What is proved? | [`BF16Row.correct`](AsIf/X86/BF16Row.lean) states that the 316-byte routine returns and writes the specified bytes, under its argument, memory and [instruction-model](docs/x86.md) assumptions. |
| Which linked executables contain the bytes? | `make row-text` compares the Lean literal, object, linked and mapped code of the packed, ISA and schedules tests. A timing claim also needs evidence about dispatch in the benchmark. |
| Does the hardware agree? | `make cpu-all packed-all` runs every binary32 word on the host CPU. `make gpu-capture` compares [the binary reported by RADV](tools/check_radv.py). Instruction fetch on the GPU is unobserved. |

The [masked conversion study](docs/bf16-masked.md#what-the-clock-measures)
goes one step further. [CLM-133c through CLM-133e](docs/claim-register.md#least-active-reads-after-a-bf16-conversion)
follow the two routines into a timed process. The [dispatch check](benchmarks/row_dispatch.py)
compares mapped code with the [recorded bytes](benchmarks/evidence/row-dispatch.json)
and checks which routine the loop called. Two routines can write identical
outputs while having different costs. The [swap test](benchmarks/test_row_study.py)
exercises exactly this failure.

Run the following checks in the development shell on Linux x86-64.

```sh
make doctor proof replay
make x86-text row-text cpu-all
make packed packed-all   # needs AVX-512 BF16
make gpu-evidence        # replay the RADV archive
make gpu-capture         # live, requires the pinned RADV device and Mesa 26.3.1
```

The [live target](kernels/targets.mk) also runs `gpu-isa`, which checks
a sample and the presence of a termination instruction. The
[binary comparison](tools/check_radv.py) requires RAPHAEL_MENDOCINO.
Use `gpu-all` for the additional complete word sweep.

`make proof` builds the proofs and checks their axioms. `make replay` checks
them again with a separate process that trusts only the Lean kernel.

## What is trusted

- The Lean kernel, and the axioms `propext`, `Classical.choice` and
  `Quot.sound`.
- The hand-written models of x86, AArch64, RISC-V, SPIR-V and RDNA 2
  instructions. Check each leaf's rounding hypotheses. Ordinary floating-point
  operations can require [MXCSR](docs/x86-isa.md) to select nearest rounding
  with DAZ and FTZ off. The [packed BF16 model](AsIf/X86/Packed.lean)
  specifies conversion independently of those settings.
- The interval libraries behind the elementary functions (FLINT and MPFR).
  [36 of the 100 functions](docs/math-audit.md) were also compared with
  CORE-MATH.
- The compiler, assembler and loader, except where a byte check covers them.

[Planted defects](tests/mutations.py) test whether the main checks can fail.
They cover a fixed list only.

## Optional model reproduction

This demonstration downloads external files. Review the
[input sources](docs/llama.md) first. It needs Linux x86-64 with AVX-512 VNNI
and the development shell. Build and run on the same host.

```sh
make smol-fetch llama-build
bash tools/prepare-smol.sh
make llm-smol llm-sampling llm-paged-attn
```

The helper checks the hash of the input and of the Q4 model it writes. Some
of these tests skip the model part when the weights are missing, so read the
output.

A match on the [41-token prompt](docs/smol-4silicon.md) is evidence for that
workload, batch size and thread count. The proofs of single operations do not
imply that arbitrary model runs agree. Timings against llama.cpp are not
comparable, because the two runtimes scale activations differently.

### Compare CPU and Vulkan bytes on the AMD host

```sh
make inference-vulkan
```

The Vulkan program checks four reference hashes and writes its full trace to
`build/inference-vulkan.words`. The CPU program checks the model and its own
digest, then compares every word after removing alignment padding.

| Compared item | 32-bit words |
| --- | ---: |
| Generated token IDs | 24 |
| All 24 score rows | 1,179,648 |
| Keys, 30 layers | 374,400 |
| Values, 30 layers | 374,400 |

The prompt produces the first token and 23 more passes produce the rest. Each
cache reserves 65 positions and fills 64, so 11,520 of the words are zeros
that no computation wrote. On a Ryzen 9 9950X and its RADV GPU all 1,928,472
words matched. Their SHA-256 is
`e447b7decba2ff96f8fd85bac0e45c30888e36745fb1ca50cb62159d3a479197`.
Hidden activations are not compared. An earlier version of this test
[could pass without the GPU's output](docs/inference-audit.md).
