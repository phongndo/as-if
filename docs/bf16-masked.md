# Which FP32 lanes must be read twice?

[Method](methodology.md) · [Conversion rule](bf16.md) · [Instruction model](x86.md) · [Frozen plan](../benchmarks/row-study-plan.md) · [Receipts](../benchmarks/evidence/row-study.json)

Suppose we throw away the inputs to a packed BF16 conversion and retain
only the hardware answers. A zero might have come from an actual zero,
or from a tiny number the instruction flushed. A second look can settle
the question. **Which inputs must we recover, and what does that buy in
a real loop?**

The exact answer depends on how we can obtain more information. For one
conversion, a side message needs [129 possible values](#one-word).
For a group of independent conversions, if we can only ask for original
words, [exactly the lanes showing either zero](#from-an-answer-to-a-load-mask)
must be available. The [masked routine](../kernels/x86_64/row_masked.S)
meets that second bound after every full probe. That leaves a performance
question for the [comparison](#what-the-clock-measures).

## One word

The reference rounds binary32 to BF16 with round-to-nearest, ties-to-even,
and gradual underflow. It preserves infinities and signed zeros. For NaNs
it keeps the sign and high payload bits and sets the quiet bit. It returns
the word alone. The [hardware model](../AsIf/Optimizations/BF16Lift.lean)
flushes every input with a zero exponent field. Consider positive inputs.

| FP32 bits | Hardware | Reference | Reason |
| --- | --- | --- | --- |
| `00000000` | `0000` | `0000` | True zero |
| `00008000` | `0000` | `0000` | Halfway, ties to zero |
| `00008001` | `0000` | `0001` | Just above halfway |
| `007fffff` | `0000` | `0080` | Rounds up to a normal |
| `00800000` | `0080` | `0080` | Already normal |

[`mismatch`](../AsIf/Optimizations/BF16Lift.lean) identifies the wrong
magnitudes as `00008001` through `007fffff` inclusive. The set of
**ambiguous** magnitudes starts at zero. Even an answer that happens to be
correct may leave the reference result undetermined.

For either signed hardware zero $z$, every reference encoding from $z$
through $z+128$ is possible. For magnitude $k$ in that range relative
to $z$, the input of the same sign with magnitude $65535k$ is a witness.
[`zero_range` and `guard_exact`](../AsIf/Optimizations/BF16Observation.lean)
give the complete inverse answer set and prove that every reachable
nonzero hardware result already forces its reference word. A message
with fewer than 129 values collides on two witnesses. Sending the
offset on zeros and a dummy value elsewhere attains the bound.
[`necessary` and `sufficient`](../AsIf/Optimizations/BF16Observation.lean)
charge a fixed alphabet per input. The sign is already known.

## From an answer to a load mask

Now allow queries of complete source words at chosen positions. A set of
answers suffices if every compatible input vector has the same reference
output. A missing ambiguous lane permits two vectors differing just
there. This works even when the actual input there was exactly zero.
Reading the other lanes cannot help. The result depends on independent
inputs and no other retained information. For example, saving a single
bit saying the instruction was wrong would let us skip all true zeros.

| Step | Checked statement |
| --- | --- |
| [Word vectors](../AsIf/Optimizations/BF16Observation.lean) | `reread_iff` characterizes all sufficient sets. `packed_reread_iff` specializes it to the lane order of a two-source conversion. |
| [Byte memory](../AsIf/X86/BF16MaskedLanes.lean) | `memory_reread_iff` constructs alternative memories agreeing even outside the 256-byte group. It relates both halves of each mask to their original dwords. |
| [Access permissions](../AsIf/X86/BF16MaskedAccess.lean) | `minimal` equates safety of the post-probe instructions through the point before stores with [`Forces`](methodology.md#one-contract) given the packed results and the permitted word reads. |
| [Decoded loop](../AsIf/X86/BF16Masked.lean) | `correct` constructs a returning execution on the [byte sequence](../AsIf/X86/BF16MaskedCode.lean). `result` specifies all executions by determinism. |

A full probe converts 64 words. It tests the magnitudes of both packed
results, then repairs marked lanes with masked loads. Adding `00800000`
to those FP32 encodings puts them into the first normal binade. After
conversion subtracting 128 from the packed encodings gives the required
rounding, including the carry to a normal result
([`lift_correct`](../AsIf/Optimizations/BF16Lift.lean)). All reloads
precede both stores. The loop resumes probing and uses the
[relocated exact suffix](../AsIf/X86/BF16MaskedCode.lean) for fewer
than 64 remaining words.

The [row contract](../AsIf/X86/RowContract.lean) requires source,
destination and return-slot endpoints strictly below $2^{64}$. A nonempty
output avoids the return slot and either starts at or below the source
or lies wholly beyond it. This includes in-place packing. The timed
calls use disjoint buffers. The original probe still needs permission to
read the whole group. The minimum applies **after** the probe and counts
active dword reads under the stated information restriction. It gives
no bound on cache traffic, cycles, or code that keeps the source in
registers.

## What the clock measures

The [original loop](../kernels/x86_64/row.S) switches to exact conversion
for the full suffix at the first ambiguous group. Only the failed group
is fetched twice. [`probe64`](../experiments/bf16/schedule.S) resumes
probing after repairing an entire failed group. Masked resumes after
repairing only ambiguous lanes. All three count a single read per tail
word. For $F$ failed groups if probing continues, and $A$ ambiguous lanes
inside them, their respective extra active reads are
$64\,\mathbf{1}_{F>0}$, $64F$ and $A$.

The [matched inputs](../benchmarks/row_inputs.py) hold the **entire
answer** fixed at 4,096 copies of `0080`. The table gives counts
[reconstructed from inputs](../benchmarks/row_evidence.py), beyond the
first read of each word.

| Input | Where `007fffff` replaces `00800000` | Original | `probe64` | Masked |
| --- | --- | ---: | ---: | ---: |
| `same` | Nowhere | 0 | 0 | 0 |
| `first` | Word 0 | 64 | 64 | 1 |
| `last` | Word 4032 | 64 | 64 | 1 |
| `group` | First 64 | 64 | 64 | 64 |
| `spread` | Every 64th | 64 | 4,096 | 64 |
| `all` | Everywhere | 64 | 4,096 | 4,096 |

[The two predictions](../benchmarks/row-study-plan.md) compare
`first` with `last` and `group` with `spread`. In each comparison
the active reads of each of original and masked stay constant.
The original changes how much of the suffix uses exact conversion in
the first comparison. Masked changes how often it branches to repair
in the second. Changing the placement of ambiguity also changes data,
order and timing. These contrasts cannot isolate a cost per load.

The [dispatch check](../benchmarks/row_dispatch.py) compares mapped
code with [pinned image data](../benchmarks/evidence/row-dispatch.json).
The [instrumented loop](../benchmarks/row_dispatch.S) inside the timer
checks the arguments, target and return of each invocation. The
[driver](../benchmarks/row_study.py) poisons the output before each batch
and checks every byte left by the **last invocation**. Earlier outputs
are overwritten. The driver also checks the input and the caller
records. An output-only check would miss substitutions among the six
rows above. The [equal-output swap](../benchmarks/test_row_study.py)
and [dispatch controls](../benchmarks/test_row_dispatch.py) exercise the
difference. Dispatch checks cost time on both sides.

These checks bridge the [316-byte original](../AsIf/X86/BF16Code.lean)
and [434-byte masked](../AsIf/X86/BF16MaskedCode.lean) functions to the
timed path. The machine proofs stop at those functions. The harness,
loader, clock and execution of the instruction semantics on the processor
remain trusted. [State comparisons](../tests/isa/Packed.lean) check the
instruction model separately. A decoded read count is never a hardware
performance counter.

### Comparison

The [frozen matrix](../benchmarks/row_plan.py) includes the exact CPU
type-table entry from [the pinned ggml revision](../benchmarks/llama.mk),
integer and lift variants, and alternative assembly schedules. The
flushing hardware control fails on `00010000`. The relaxed public ggml
conversion has a different contract. Neither is eligible.
[The protocol](../benchmarks/paired-protocol.md) uses 30 paired blocks
per cell, two logical processors, two link orders and three seeds on a
single Ryzen 9 9950X. The reported ratio is baseline time divided by
candidate time. **Above one favors the candidate.** A consistent
advantage requires all twelve lower endpoints above one, and no short
or drifting cell. The symmetric rule decides a loss. All remaining
comparisons are inconclusive. These are conversions of rows with checked
dispatch, including the per-call checks. They measure no application
speedup.

**The minimum did not pick a general winner.** Masked beat every one
of the 16 exact alternatives on just `bits`, the raw-word workload.
There its closest comparison, against `probe64`, gave 1.052–1.086×.
On `spread` it beat that same baseline by about a fifth yet lost to
the original. The tests support keeping the result as a workload study.

The [CPU 11](../benchmarks/evidence/row-study-11.tar.gz) and
[CPU 14](../benchmarks/evidence/row-study-14.tar.gz) archives cover
100,800 paired blocks. Each entry below spans the twelve paired medians
for masked against the named baseline. **A** means advantage, **L** loss
and **I** inconclusive under the interval rule before rounding. The
last column counts advantages across all 16 comparisons for that row.

| Row | Original | `probe64` | ggml CPU | Wins |
| --- | ---: | ---: | ---: | ---: |
| `dense` | 0.999–1.001 I | 0.998–1.003 I | 3.223–3.600 A | 14 |
| `early` | 1.695–1.811 A | 0.988–0.997 L | 3.161–3.271 A | 15 |
| `late` | 0.976–0.990 L | 0.975–0.991 L | 3.022–3.420 A | 14 |
| `zero` | 0.630–0.716 L | 1.118–1.204 A | 1.279–1.297 A | 5 |
| `bits` | 1.280–1.405 A | 1.052–1.086 A | 2.333–2.533 A | 16 |
| `tiny` | 0.976–1.018 I | 1.166–1.183 A | 1.556–1.636 A | 15 |
| `tail` | 0.980–1.003 I | 0.985–1.020 I | 1.730–1.996 A | 12 |
| `same` | 0.998–1.002 I | 0.999–1.003 I | 3.189–3.608 A | 14 |
| `first` | 1.650–1.721 A | 0.986–1.000 I | 3.346–3.499 A | 15 |
| `last` | 0.970–0.999 I | 0.967–0.990 L | 3.065–3.540 A | 14 |
| `group` | 1.627–1.808 A | 0.990–1.000 I | 3.159–3.538 A | 15 |
| `spread` | 0.713–0.716 L | 1.199–1.205 A | 1.277–1.300 A | 4 |
| `all` | 0.712–0.715 L | 1.199–1.205 A | 1.276–1.296 A | 5 |
| `stream` | 0.998–1.003 I | 0.996–1.002 I | 1.010–1.017 A | 6 |

**Predictions.** In all twelve matched configurations, moving the only
ambiguous word from the last group to the first increased the
original/masked ratio by 0.663–0.745. Clustering 64 ambiguous words in
one group instead of spreading them increased it by 0.912–1.093.
The signs held in the first and last ten blocks and in each order
([contrast calculations](../benchmarks/row_report.py)). These are
differences of ratios, with no probability statement.

**Fewer reads.** The [prespecified](../benchmarks/row-study-plan.md)
test against `probe64` found an advantage on `spread`, `zero` and
`bits`. It did **not** find a loss on that trio. Elsewhere in the
matrix, `early`, `late` and `last` each have one extra active word
for masked against 64 for `probe64`, yet masked loses all three
comparisons. These are secondary observations. For example, on `last`
the outer endpoints were 0.965 and 0.993. Neither operation counts nor
the information bound explain the time difference by themselves.

**Checks on interpretation.** [Replay](../benchmarks/row_evidence.py)
records zero excluded parts, short cells or drift flags. There were 36
individual baseline batches and 902 candidate batches below the
calibration target. All remain in the results. On the 33-word `tiny`
case the two proved paths have a common exact suffix and their ratio
spans one. On the 96 MiB `stream` case the ratio to ggml is close
to one. On `bits` the `probe64` comparison gives masked call medians
of 51.6–61.3 ns against 54.5–66.4 ns for `probe64`. Every block
favored masked and both order subsets were above one in every cell. Even there, three generated seeds
cannot establish a gain on a trained model.

[Reproduce the full experiment](../benchmarks/row-study-plan.md) or run
the portable [reader](../benchmarks/row_evidence.py) with `--report`
for all paired decisions and `--show` for the underlying cell statistics.
Replay the two sessions and check the comparison table with
`python3 -BO benchmarks/study_tables.py bf16`.
Keep the [earlier trial](bf16.md#which-routine-was-timed) separate.

## Relation to earlier work

Intel documents the [two-source conversion](https://cdrdv2-public.intel.com/929355/326018-093-sdm-vol-2c.pdf#page=38).
[An independent reproduction](https://github.com/JuliaMath/BFloat16s.jl/issues/125)
illustrates the subnormal discrepancy. Related ingredients include
[packed integer emulation in oneDNN](https://github.com/uxlfoundation/oneDNN/blob/v3.10/src/cpu/x64/jit_avx512_core_bf16cvt.hpp#L104-L147),
[using an offset to handle tiny values](https://fgiesen.wordpress.com/2012/03/28/half-to-float-done-quic/)
and [selective fallback in glibc](https://codebrowser.dev/glibc/glibc/sysdeps/x86_64/fpu/multiarch/svml_s_expf16_core_avx512.S.html#70).
See also [certificate complexity](https://homepages.cwi.nl/~rdewolf/publ/qc/polynomials.pdf#page=13)
for the question of which input positions fix an answer.

The connection tested here runs from the exact set of possible gradual
results through a least set of active word reads to permissions on a
decoded loop and a comparison against exact alternatives. This gives a
way to test the value of a provably minimal repair on a concrete caller.
