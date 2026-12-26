# Can reading fewer lanes make an exact conversion slower?

A paired study of [two packed converters](../docs/bf16.md) on Linux x86-64.
This is the first timing plan for `as_if_bf16_masked`. The earlier
[row study](bf16-plan.md) timed `as_if_bf16_row` with a different caller.
The ratios from those trials stay separate.

## Questions and predictions

One instruction loses information. Can the caller recover exactly the input
words still needed, and is doing so useful? Both routines must produce
the same 16-bit outputs on every input. We will measure the cost of keeping
two different promises about what gets read next.

* [Original](../kernels/x86_64/row.S) commits consecutive groups of 64 until
  a speculative result contains either zero. It switches to exact conversion
  for the suffix. Only the 64 words of the failed probe are read twice.
* [Masked](../kernels/x86_64/row_masked.S) revisits only ambiguous lanes
  of that group and resumes speculation. Fewer than 64 remaining words
  take the same exact suffix code in both routines.

Let F count full groups with at least one ambiguous lane if probing
continues to the end, and A count those lanes. Above one read per word,
the original requests 64 words if F is positive, zero otherwise.
[`probe64`](../experiments/bf16/schedule.S) requests 64F and masked
requests A. These are active lanes in the specified instructions.
In particular, `spread` asks for 4,160 words in original and masked,
and 8,192 in `probe64`. For this input the original executes 260
instructions with a source memory operand and masked executes 512,
counting even a fully suppressed operand. Cache transfers and decoded
micro-operations are outside this count.

The direct test of the title is masked against `probe64` on `spread`,
`zero` and `bits`. Check A < 64F in every input description first.
A consistent loss where this holds would exhibit fewer active words
and longer elapsed time at the same probe width. Both arms keep
probing. Their instruction sequences, alignment and masks differ.

For each CPU, layout and seed let R be the median of the paired
original / masked time ratios on one workload. The
[reader](row_report.py) checks two predictions in all twelve matches.

* **Primary** · R(`first`) − R(`last`) > 0. Moving one ambiguous lane
  from word 4032 to word 0 changes the original from two to 128
  exact 32-word groups. Masked repairs one lane either way.
* **Secondary** · R(`group`) − R(`spread`) > 0. Both force the entire
  suffix for the original and 64 lane repairs for masked. The repairs
  take one trip through the slow path on `group` and 64 on `spread`.

The workload order is fixed within each session. These two contrasts
keep each arm's total active reads constant. They change positions
and branches in separate processes at different times. They cannot
estimate the cost of an isolated load. Core, session and part order
also change together.

These predictions are directional. For a consistent advantage require
the lower resampling endpoint above one in **every** cell of both sessions
against the stated comparator. For a consistent loss require all upper
endpoints below one. Otherwise report the range including any reversals.
For an advantage over the field, apply the advantage rule separately to
every eligible baseline on that workload. A directional contrast holds
across configurations only if every matched median difference has the
predicted sign. No pooling, outlier deletion, threshold tuning, hypothesis
tests or extrapolation to a model. Keep losses, inconclusive results and
failed controls.

## Contract and fixtures

Use disjoint arrays, readable little-endian binary32 words and writable
little-endian BF16 results, including the tail. Round to nearest, even on
ties. Keep signed zeros, infinities and subnormal results. Preserve the
high NaN payload bits and sign, setting the quiet bit. Check the masked,
gradual-underflow RN MXCSR controls at entry and return. Sticky flags do
not enter the observable.

[Inputs](row_inputs.py) and the expected BF16 bytes are generated with
integer arithmetic. Each output is a nearest-point comparison in units
of the smallest FP32 subnormal, with separate nonfinite handling. Rebuild
both digests on the reading side. Offsets below count elements in **each**
buffer from independent 64-byte boundaries. Default length is 4,096 and
default offset is zero.

| Case | Source |
|---|---|
| `dense` | Finite normals from kind 0 of [bf16.c](bf16.c) |
| `early` and `late` | Replace word 0 of dense by `00010000`, then for late exchange words 0 and 4032 |
| `zero` and `bits` | Kinds 1 and 2, signed zeros at every third position and raw xorshift words respectively |
| `tiny` | Kind 0 with 33 words |
| `tail` | Kind 3 with 4,099 words at offset 1 and exceptions at 4095, 4096 and 4098 |
| `stream` | Repeat one dense row 4,096 times, 96 MiB input and output combined |
| `same` | Every word `00800000` |
| `first` and `last` | As `same` with `007fffff` at 0 or 4032 |
| `group` and `spread` | Substitute `007fffff` in the first 64 positions or at every multiple of 64 |
| `all` | Every word `007fffff` |

The last six rows have exactly the same answer, 4,096 copies of `0080`.
Their seeds vary physical copies and block order only. The other rows
use seeds 11, 29 and 47 for data too. Group and lane counts describe
the modeled instructions. Cache-line loads and off-chip traffic have no
counter in this study.

## Comparisons

The [schedule](row_plan.py) tests masked against original, the exact
`ggml_cpu_fp32_to_bf16` selected by the CPU type table of
[llama.cpp](llama.mk), and all the following exact alternatives. It also
tests original directly against that ggml entry, `packed_lift`, `probe64`
and `probe128`. Every pair occurs on every workload.

* [Clang integer row](../experiments/bf16/row.c) and the
  [packed integer, lift, single and adaptive rows](../experiments/bf16/packed.c).
* All [assembly schedules](../experiments/bf16/schedule.S), including
  `pair{32,64,128,256}`, `single{64,128}` and `probe{32,64,128}`.
  Their bulk size is the numeric suffix. Each remainder jumps directly
  to `packed_lift` in these links. Only `pair32` and `probe32` of these
  nine enter the bulk loop on `tiny`. All nine have three words left
  on `tail`.

The flushing control is ineligible. On a row beginning with `00010000`
it must write zero where the two proved routines and ggml CPU entry
write one. The public relaxed ggml row does not enter the matrix.

## Timed boundary

Build with [row_study.mk](row_study.mk), Clang 23.1.5, `-O3 -march=native
-fno-fast-math -ffp-contract=off -fno-lto`. Keep the source order and
its reversal. The ggml build uses [the pinned revision and flags](llama.mk).
Freeze the plan, driver, links, controls and reader in a local revision
before the first timed part. Keep object and source hashes with each part.
Do not change libraries to chase a result.

1. Use [the linked comparison](../tools/check_text.py) with the byte
   literals in [the original proof](../AsIf/X86/BF16Code.lean) and
   [the masked proof](../AsIf/X86/BF16MaskedCode.lean). Check both DSOs.
   The rows have no external callees or literal pools. Record the timer,
   relative addresses, code ranges and constant-section digests for all
   arms in [the common image file](evidence/row-dispatch.json). Check
   actual read-only mappings, symbol resolution and the ggml CPU trait.
2. Stage [fresh fsynced files](fresh.py) per seed and part. The shared
   ggml base dependency supplies no timed entry. Check its binding.
   Record distinct digests of device, inode and change time for every
   staged copy. Compare staged file and mapped code before and after
   the part.
3. Time [the checked call loop](row_dispatch.S) with
   [CLOCK_MONOTONIC_RAW](row_dispatch.c). Each iteration checks the
   target, argument registers, batch accounting and return address.
   [The live checks](row_dispatch.py) also check stack slot, disjoint
   ranges, length, alignment and control mode. Record a normalized
   receipt **from the timed invocation** for every batch, including
   calibration and warmup. Instrumentation is charged to both arms.
4. The negative controls must reject flipped instruction bytes, a changed
   timer call, the wrong exact function, a different seed copy, an
   incomplete batch and corrupted caller records. Poison all output bytes
   with the complement of the answer before each batch. Check the entire
   output after each batch, and check the input digest before and after
   every comparison. Bind both buffer views to their live addresses
   and extents. Check the returned source pointer before reading words
   0, 1 and 4032 (the last word if shorter) and retain the words for
   replay. They distinguish the six rows with identical answers.
   A repeated correct answer by itself cannot certify
   the target or repetition count.

These checks connect the observed calls to
[`BF16Row.correct`](../AsIf/X86/BF16Row.lean) and
[`BF16Masked.correct`](../AsIf/X86/BF16Masked.lean) under their
[argument conditions](../AsIf/X86/RowContract.lean) and the
[modeled machine](../docs/x86.md). The timer has two static clock
calls. Reject `LD_PRELOAD` and `LD_AUDIT` overrides. Trust the timer,
runtime clock provider, loader, kernel, traces and hardware. Execution
counts inside a row, other binaries and competitors remain outside
the machine proofs.

## Sessions and refusal

Apply [the common protocol](paired-protocol.md) to both sessions.
This includes the first stable warmup, calibration, short and drifting
cell rules, per-window CPU accounting, resampling and refusal policy.
The two sessions contain [105 parts each](row_plan.py). Each part
retains all three seeds, with four pairs and two layouts per ordinary
part and one pair and one layout per stream part. This gives 3,360 cells
and 100,800 paired blocks over the [complete design](test_row_study.py).

Report ns/row and ns/element. The [design test](test_row_study.py)
counts four to 24 candidate-first blocks per cell. In addition to the
full 30-block comparisons, repeat the two prespecified contrasts on
both ten-block subsets and both order subsets as sensitivity checks.
No preliminary ratio measurements of this new algorithm were made.

## Commands

With the pinned [external build](llama.mk) in place, run the following
after [toolchain setup](../docs/running.md). Keep build and quiet jobs
separate. Use the archived revision for acquisition.

```sh
python3 -B tools/zlock.py --mode heavy -- make row-study-text packed-all
python3 -B tools/zlock.py --mode build -- python3 -BO benchmarks/row_study.py --check
python3 -B tools/zlock.py --mode quiet -- python3 -BO benchmarks/row_study.py --series --cpu 11
python3 -B tools/zlock.py --mode quiet -- python3 -BO benchmarks/row_study.py --series --cpu 14
python3 -BO benchmarks/row_evidence.py --save
python3 -BO benchmarks/row_evidence.py --show
python3 -BO benchmarks/row_evidence.py --report
```
