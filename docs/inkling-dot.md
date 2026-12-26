# Faster expert dots with the library's rounding order

Two CPU paths for the same model can agree on every quantized input
byte and still disagree on most outputs. Choosing which path to preserve
changes the available optimizations. This study measures the **raw row
dot before the tensor-wide scale**. The [model study](inkling.md) treats
later observations and expert selection separately.

On one Zen 5 core, the reused gate/up matrix ran 3.620–3.675× as fast
as the ggml row function with prepacked weights and 2.401–2.416× with
GCC grouping scales on the original weights. Streams of matrices give
3.230–3.256× and 1.195–1.200×. **The ggml baseline is weak on this CPU.** It uses
256-bit vectors and [no VNNI instructions](#what-was-faster).

## What was compared

The inputs are the gate/up and down weights of block 6, expert 47 of
Thinking Machines' Inkling 2 Mini, plus 18 inputs per matrix from CPU
captures. Both matrices have 2,304 output rows. Their widths are 2,304
and 1,152. The [weight check](../tests/inference/inkling/weights.py)
compares the relevant records to [publisher tensors](https://huggingface.co/thinkingmachines/Inkling-2-Mini/tree/5703cc202c340ac1bfcaa761345d5fd4cfc1d21c).
The [exporter](../tests/inference/inkling/experts.py) verifies the
capture identities before building the same input packet for two hosts.

The [probe](../tests/inference/inkling/ggml_probe.py) checks the CPU
dispatch table and calls the actual Q8_0 encoder and NVFP4 row function
of llama.cpp build 12977 (`1579b02`). One run used the Apple M5 Pro,
`libggml-cpu-apple_m4.so`. The other used the Ryzen 9 9950X,
`libggml-cpu-zen4.so`. The filenames identify the two libraries. The pinned
inputs and outputs are private. The [reader](../tests/inference/inkling/test_q8.py) checks
their SHA-256 identities, exact lengths and every activation and result.
The independent [integer reference](../tests/inference/inkling/q8_ref.py)
replays the two orders from the original bytes. The synthetic controls
need neither library nor weights. `make nvfp4-portable` checks the
synthetic cases below. The counts in the table require the captures.

| Projection | Rows × inputs | Different Q8_0 bytes | Different raw output words |
|---|---:|---:|---:|
| Gate/up | 2,304 × 18 | 0 | 33,227 / 41,472 |
| Down | 2,304 × 18 | 0 | 31,017 / 41,472 |

Those are deterministic counts on a selected expert. A change in a
binary32 word alone establishes no change in output quality, expert
selection or even the value after the next rounding.

### First separate quantization from accumulation

1. Put 11 and `0x1.62c58cp-5` in the first two positions of an otherwise
   zero 64-vector. Use just the second position in the dot. The
   [Arm path](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/arch/arm/quants.c#L43)
   uses the reciprocal of a rounded scale. The
   [x86 path](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/arch/x86/quants.c#L302)
   divides 127 by the maximum. With RN-even binary32 intermediates,
   `RN(1/RN(11/127))` and `RN(127/11)` straddle a code boundary after
   multiplication by the second input. The recorded half scale is
   `0x2d8b` in both. The codes are 0 and 1. Both dot orders return
   `0x00000000` on the former bytes and `0x3db16000` on the latter.
2. Hold the bytes fixed. Three nonzero products, +341,376, +2⁻¹⁰
   and −341,376 at positions 0, 16 and 32, suffice.
   [Arm](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/arch/arm/quants.c#L815)
   loses the small term in the first pairwise addition. The two
   large terms cancel first in one [x86 accumulator](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/arch/x86/quants.c#L1086).
   Measured results were +0 and 2⁻¹⁰ (`0x3a800000`). Both CPU
   encoders give exactly the same packet for this example.

These two examples are unit inputs in `ggml_probe.cases`. Each
separates one source of disagreement even if the other is removed.

## Arithmetic contract

* A weight record is 36 bytes. Each of its four unsigned E4M3FN
  scales (codes 0 through 126) multiplies 16 E2M1 values. The signed integer code
  for twice the nibble value lies in ±{0,1,2,3,4,6,8,12}. A Q8_0
  record is 34 bytes with a nonnegative finite binary16 scale,
  including +0 and subnormals, followed by 32 signed bytes in
  [−127,127]. Negative zero scales are outside this interface.
* Let `q` be a Q8 code, `u` the doubled nibble, `s` the decoded
  weight scale and `d` the decoded activation scale. Each contribution
  is `(u*q)*(s*d/2)`. The common integer unit is 2⁻³⁴. Integer
  subdots of up to 16 inputs are exact. The scales' product including
  the factor of one half is exact in binary32. A scaled **subdot**
  can still need rounding.
* Start at +0, use nearest-even binary32 FMA for every grouped update,
  then binary32 additions in the specified tree. Arm order updates
  accumulator `j mod 4` with all 16 terms of group `j` and folds
  `(0+1)+(2+3)`. The x86 order partitions each group into four
  consecutive fours, updating `4*(j mod 2)+k` for part `k`. Fold by
  adding the upper four to the lower four, then by gaps two and one.
  Preserve all 32 result bits. The benchmarks use gradual underflow
  and masked traps. Exception flags and `errno` are unobserved.
* [The API](../kernels/nv_q8.h) uses little-endian records. The
  measured matrices have widths divisible by 64 and rows divisible
  by 16. Maximum width is 4,096. Inputs, scratch and outputs are
  disjoint. Raw direct kernels trust the validity of individual
  records. The packed entry points need intact metadata and storage.
  The integer reference does not use packed tables or SIMD intrinsics.

### Where reassociation first fails

[`NVMinimal.threshold`](../AsIf/Optimizations/NVMinimal.lean)
quantifies over permutations of the same decoded elementary terms
and the model's group and addition trees. The sharp support threshold
for **all** such trees to agree is two nonzero terms. An individual
scaled elementary product fits, including the factor from the weight
code. With at most two nonzeros there is just one potentially inexact
addition. The three-term example refutes the universal property for
every larger support bound. Many denser individual inputs still agree.
The statement does not assert that every such permutation is a legal
GGUF rearrangement.

### When may a fused update be split?

[`NVCancel.universal`](../AsIf/Optimizations/NVCancel.lean)
characterizes replacement by a rounded multiply and a rounded add
for every finite incoming accumulator in the model, with +0 as the
only zero. It is valid exactly when the scaled integer subdot is
representable. For necessity take the opposite of the rounded product
as the accumulator. Cancellation exposes any nonzero residual on the
grid.

For a concrete witness, use the scaled contributions −16,778,124
and +16,778,125 in units of 2⁻³⁴. The latter rounds to the even lower
neighbour. Two fused updates in this order leave 2⁻³⁴. Reversing the
updates or rounding the two products separately leaves +0.
`NVCancel.fusion` proves the base case. [The family](../tests/inference/inkling/test_fusion.py)
varies sign, exponents and order. The two actual CPU calls each
matched their specified order on all 1,744 cases. The portable split
control changes 872 of the x86 words.

A stronger guard needs only the activation group and its scale. Strip
the common power of two from the Q8 codes, and call the resulting
absolute values `c`. Let `S` be their sum, `a` the smallest odd
entry and `b` the smallest entry congruent to 2 modulo 4 if present.
For a nonzero group the largest attainable odd part of a nonzero
integer subdot is

`P = max(12*S − 9*a, (12*S − 9*b)/2)`,

omitting the second candidate if there is no `b`. Let `m` be the
odd part of the binary16 scale's integer significand. The exact test
for splitting for every legal set of weights, weight scale and incoming
accumulator is **`15*m*P < 2^24`**. All-zero codes and a +0 activation
scale are unconditional successes. Checking only odd sums misses
`[127,2]`. The odd maximum is 405, but twice 765 is attainable. The
difference matters at `m=2047`.

[`FP4Peak`](../AsIf/Optimizations/FP4Peak.lean) proves the bound and
attainment. [`NVGuard.safe_iff`](../AsIf/Optimizations/NVGuard.lean)
specializes it to groups of up to 16 legal codes and the actual scale
domain. [The C guard](../kernels/nv_q8_guard.h) is checked against a
[reachable-sums oracle](../tests/inference/inkling/test_peak.py).
The extended run exhausts all 11,716,640 sign and permutation classes
of four codes for the peak. It samples one half per class. Separate
checks cover every allowed half on a witness and literal scale and
nibble enumerations on small groups. There is no claim of exhaustive
C execution over the full product space.

### How often did that freedom help?

[The replay](../tests/inference/inkling/guard_report.py) processes
18 activations and 2,304 rows per matrix. The gate is independent of
the weights and evaluated once per activation group. Each decision
covers all the rows. The last three counts compare a deliberately
unsafe unconditional split with the fixed fused x86 order.

| Quantity | Gate/up | Down |
|---|---:|---:|
| Four-code groups certified | 4,106 / 10,368 | 3,436 / 5,184 |
| Whole 32-code records with all eight groups certified | 251 / 1,296 | 179 / 648 |
| Exact products on the observed weights | 23,625,548 / 23,887,872 | 11,882,385 / 11,943,936 |
| Updates changed with the same fused incoming value | 86,821 | 24,271 |
| Row dots whose accumulator histories differ | 35,956 | 18,320 |
| Different final raw row results | 8,258 | 3,272 |

Many local changes disappear by the final addition. Conversely, a
low fraction of inexact products gives little protection across a long
chain of updates. An independent integer replay reproduces the captured
fused words and the deliberately split scalar C outputs at every row.
All guarded loops lost to their controls in a [selection
screen](../benchmarks/q8-scale-plan.md#second-screen) whose timings are not
archived. The timed kernels therefore keep fused instructions.


## Replace scale decoding with a shift

There are two independent powers of two. The factor 1/2 comes from
the integer weight table. The rest is a change of representation.

* When the matrix will be packed anyway, use one byte per scale.
  Normalize the seven subnormals, keep zero and add 56 to a normal
  code. The implementation has eight special inputs including zero.
  Interpret `tag << 20` as binary32. It gives `(s/2)·2⁻¹¹²`.
  Lift `d` by 2¹¹² once and multiply. Even the largest allowed `d`
  fits. [`NVScale.direct`](../AsIf/Optimizations/NVScale.lean)
  proves equality to a direct scale product. Both multiplies are
  exact, including in directed modes.
* For an unmodified matrix, interpret the unsigned code shifted left
  seven as binary16, then widen. The result is `s/256`. The small
  codes require genuine half subnormal support. This trick also
  appears in [RDNA 3 FP8](https://github.com/j0nsh1n/rdna3-fp8#a-e4m3-to-fp16-by-bit-shifts)
  and [Volta Forever](https://github.com/nbald/volta-forever/blob/main/docs/emulations.md#L495-L507).
  The [raw kernel](../kernels/x86_64/nv_q8_scale.h) can multiply
  the widened activation scale by 128 or restore 128 just once
  after the horizontal sum. The first variant is named `split` in
  the [scale study](../benchmarks/q8-scale-plan.md). Both use FMA
  throughout. [`Dot.split` and `Dot.restore_seven`](../AsIf/X86/PinDelayed.lean)
  include the shift, half conversions and compensation.

### How far can the scale move?

The harder question concerns moving it past **rounded** operations.
Even powers of two can fail at the edge of the format. The following
bounds use the project's binary32 nearest-even word model.

1. Take any lane starting at +0 and update it with arbitrarily many
   legal groups of at most `k` elements each (`1 ≤ k ≤ 16`). For
   maximum step `D` the first power of two with upward spacing at
   least `2D` stops further growth. At equality it is the even
   endpoint. Monotonicity and sign symmetry bound every sequence.
   Repeating the maximum step reaches this barrier because each lower
   representable value rounds strictly upwards. [`PinCap.sharp`](../AsIf/X86/PinCap.lean)
   gives least magnitude bounds, **2⁶¹** for four and **2⁶³** for
   sixteen. These are bounds before the horizontal sum. A realistic
   row can be much shorter than the attaining sequence.
2. Each nonzero exact scale is a multiple of 2⁻³⁴. Rounding an
   accumulator keeps this grid. The upper bound leaves space for
   a binary tree of additions of depth at most 64. Divide each
   exact scale by 2ᵗ, round it and run the same FMAs and additions,
   then multiply by 2ᵗ once. [`PinDelayed.sharp`](../AsIf/X86/PinDelayed.lean)
   shows that among integer `0 ≤ t ≤ 127` this preserves every
   result **if and only if `t ≤ 115`**. With gradual underflow the
   grid goes down to 2⁻¹⁴⁹. At 116 the least scale rounds to zero,
   even for a single unit product. If every scaled factor and partial
   result must also be normal or +0, `no_tiny_iff` gives **`t ≤ 92`**.
   The depth bound is sufficient. No necessity claim is made about
   depth. The equivalence compares the two rounded circuits in the
   same order. It does not give a correctly rounded real dot product.

These proofs begin at decoded groups. They do not prove that the
C loads, SIMD rearrangements or linked calls supply the intended
groups. Independent byte decoders, physical calls and exact comparisons
of both result orders test that obligation on the fixtures.

## Two dead inputs that slowed the loop

The first [direct row implementation](../kernels/x86_64/nv_q8_direct.h)
took about twice as long as the installed ggml kernel. In the Clang
23 loop two VPINSRW instructions each read XMM0 to fill the unused
words of an inserted activation scale. This is the previous iteration's
sum. Unpacking and widening use the two inserted halfwords and discard
two others before the next update. The instructions still have to
wait for the old sum. Changing either one alone leaves a path from the
sum back to both live broadcasts.

[PinMerge](../llvm/PinMerge.cpp) uses an available loop-invariant
zero register after register allocation, when the merge operand is
marked undefined and a narrow set of liveness and control-flow checks
passes. It changes two bytes (`79 → 69` in hex, at offsets `e3` and
`ea` in the [.text section](../tests/llvm/pin.py)), selecting XMM2 for XMM0. There is no added zeroing
instruction. Breaking false dependencies has a [long history in
LLVM](https://lists.llvm.org/pipermail/llvm-commits/Week-of-Mon-20160808/381158.html).
[LLVM's pass](https://llvm.org/doxygen/BreakFalseDeps_8cpp_source.html)
and this restricted post-allocation experiment have different selection
rules. The improvement here depends on which bytes the stock compiler
emits in the first place.

[`Pins.equivalent`](../AsIf/X86/Pins.lean) decodes the measured
eight-instruction slice and proves equality for both broadcasts
and read addresses, for arbitrary initial registers and memory in
the model. Conversion and multiplication are lane-local functions.
The [object check](../tests/llvm/pin_bytes.py) binds the tested slice
to bytes. Neither is a proof of general LLVM pass correctness, of
all x86 effects, or of the scheduling explanation.

### Counterexample with observable status

Unused halfwords reach the converter. The [MIR case](../tests/llvm/pin_status.py)
returns 1.0 either way but can change MXCSR invalid. Even a **finite**
starting accumulator suffices. In the [Clang row](../tests/llvm/pin_row_status.py)
seed with `0x1.02p121f`. The upper halfword is `0x7c01`, a signaling
NaN when read as half. The row returns `0x7d810000` with MXCSR
`0x1f81` before and `0x1f80` after the forced change. The
[conversion semantics](https://cdrdv2-public.intel.com/789584/326018-sdm-vol-2c.pdf)
matter even if the resulting lane is never returned.

The pass requires `-as-if-pin-unobserved-status` and declines
direct observers. The caller must still exclude traps and indirect
observers. For the measured zero start, [`PinBound.discarded`](../AsIf/X86/PinBound.lean)
proves the two discarded inputs are +0 or normal if the source dword
is the modeled accumulator prefix. This rules out that specific NaN
mechanism under a register invariant. It does not prove the invariant
for the entire binary or make flags generally unobservable.

### Isolate each dependency

The [edge study](../benchmarks/pin-edges-plan.md) uses 2,304 rows
truncated to the same prefix at six widths, starting at 64 columns
(one iteration). At 64 all five variants have median ratios within
0.4% of parity across layouts and inputs. At full width changing just
the first or second source gives 1.049–1.054× or 1.051–1.055×.
Changing both gives 2.593–2.635×. An invariant nonzero source or
a fresh in-loop zero both give 2.626–2.637×. This passes the
preregistered mechanism check. All three two-edit controls break
both dependencies. None requires a special property of the preheader
zero. These times do not measure individual instruction latencies.

## What was faster?

Ryzen 9 9950X, Linux, one thread on CPU 14 with its SMT sibling
monitored. Clang 23.1.5 and GCC 16.2.0 use `-O3 -march=znver5`,
no fast math, no implicit contraction and no LTO. The installed
ggml build has its own flags. In the pinned library,
`ggml_vec_dot_nvfp4_q8_0` uses 256-bit `vpmaddubsw` and `vpmaddwd` with
`vpsignb`. It has no `vpdpbusd` and no ZMM register, while the packed kernel
uses both. The ggml rows therefore mix instruction selection with the changes
studied here. These are single-token raw projection
times. They include preparing the activation for each matrix call
after Q8 encoding. The supplied scratch, allocations, routing and
later model work are outside timing. The Arm result, where timed,
was implemented on this same AMD machine.

Entries below are **reused gate/up**, eight-lane order, one matrix.
For each pair the three selected captures and two link orders give
six medians of 30 randomized paired blocks each. Times are marginal
medians in µs. Ratios use within-pair observations. The last column
gives the outer limits of six separate 10,000-draw paired bootstrap
intervals, which have no joint coverage. The
[reader](../benchmarks/nv_q8_evidence.py) reports all cases individually,
including losses.

| Matched comparison | Baseline µs | Candidate µs | Ratio | Range of per-cell intervals |
|---|---:|---:|---:|---:|
| [ggml to packed, 16 rows](../benchmarks/nv-q8-plan.md) | 175.9–176.3 | 48.0–48.6 | 3.620–3.675 | 3.612–3.690 |
| ggml to pack and call once | 174.2–176.0 | 214.0–244.9 | 0.711–0.819 | 0.710–0.822 |
| [ggml to raw, four rows](../benchmarks/nv-q8-direct-plan.md) | 176.1–181.8 | 89.7–90.6 | 1.962–2.016 | 1.957–2.023 |
| ggml to raw, one row | 173.2–178.7 | 343.0–343.4 | 0.504–0.520 | 0.503–0.521 |
| [Clang row to two merge edits](../benchmarks/pin-merge-plan.md) | 343.8–344.2 | 130.6–131.0 | 2.625–2.634 | 2.622–2.643 |
| ggml to that edited row | 176.2–176.6 | 132.7–133.2 | 1.325–1.330 | 1.323–1.331 |
| [GCC four rows to grouped scales](../benchmarks/q8-scale-plan.md) | 85.1–85.6 | 73.7–74.3 | 1.154–1.161 | 1.150–1.163 |
| Same source change with Clang | 90.7–91.1 | 92.6–93.2 | 0.975–0.980 | 0.974–0.983 |
| ggml to GCC grouped | 176.7–177.4 | 73.2–73.8 | 2.401–2.416 | 2.397–2.420 |
| ggml to GCC interleaved, one row | 177.0–177.3 | 114.2–114.8 | 1.543–1.549 | 1.541–1.552 |

The gains shrink when each call reads a different copy of the matrix. These
rows use 64 separately backed copies of gate/up.

| Streamed comparison | Baseline µs per matrix | Candidate µs per matrix | Ratio |
|---|---:|---:|---:|
| ggml to packed, 16 rows | 180.0–180.9 | 55.3–55.9 | 3.230–3.256 |
| ggml to raw, four rows | 178.5–185.0 | 170.1–173.3 | 1.047–1.079 |
| ggml to GCC grouped | 179.1–179.5 | 149.7–150.2 | 1.195–1.200 |
| ggml to GCC interleaved, one row | 180.6–181.1 | 121.0–121.4 | 1.488–1.493 |

* Packing preserves the nine bytes per 16 weights but requires a
  second matrix buffer during conversion. Subtracting the reused
  time from pack-and-call and assuming a constant saving on later
  calls predicts **two uses** to break even against this ggml control.
  This is a cost estimate, without a timed two-use sequence. It is
  sensitive to the baseline. Comparing to the faster grouped kernel
  raises the estimate substantially.
* The 16-row packed tile is also faster than the original raw
  four-row kernel, 1.878–1.901× in their direct comparison.
  Within the Arm order the lifted tag beats the packed half scale
  control 1.047–1.061× on reused gate/up. That shrinks to
  1.003–1.009× on the stream, with intervals including parity.
* The grouped scale variant combines scale conversion across four
  rows with a two-source permutation. With Clang the change loses
  to the raw four-row control on reused gate/up but wins on streamed
  gate/up. Compare `c_raw` with `c_grouped` in the
  [primary](../benchmarks/evidence/nvqs.tar.gz) and
  [reversed](../benchmarks/evidence/nvqs-alt.tar.gz) link orders.
  For row dispatch, shifted
  scales and interleaving improve even on the repaired Clang loop
  (1.129–1.131×). Moving compensation to the exit in isolation
  gives 0.998–1.004× for GCC and 0.973–0.978× for Clang.
* Down also loses on first pack (0.773–0.899×), wins on reuse
  (3.662–3.715×) and shows the same split between GCC and Clang
  for grouping **on reuse** (1.145–1.149× and 0.972–0.975×).
  The stream inverts one ranking on gate/up: the single-row GCC call beats
  the grouped one. See the [prefetch experiment](byte-lookup.md#a-separate-unresolved-prefetch-experiment).

The studies used one prompt and a selected projection. They share
a machine, inputs and software. They cannot establish model speed,
throughput with many threads, other CPU rankings or a general benefit
from a particular instruction. No ratios are chained.

### Evidence limits

[Replay and exclusions](../benchmarks/README.md) retain the activity
failures on the packed and scale studies. Calibration targets 0.5 ms
per arm. Timed samples can fall short. There were 499 such samples
in the packed study (minimum 405,618 ns), three in the direct study
(minimum 496,108 ns) and none in the merge, edge and scale studies.
All are included. The [second screen](../benchmarks/q8-scale-plan.md#second-screen)
says “both four-term positions”. Its twelve cases actually vary
**sign and group order** at three exponent pairs and exercise one
x86 accumulator position. The original timings have no broader
adversarial preflight than that and the other listed controls.

[Follow-up cases](../tests/inference/inkling/test_positions.py)
place the tie in each of eight x86 accumulators. Within each group
the ordered pair of positions for 101 and 127 ranges over all twelve
possibilities. Each packet contains rows for both signs at every lane.
Only the two rows selected by the activation can have residuals.
All 576 packets matched the integer reference, portable and VNNI
paths, both direct compiler builds, the sanitizer build and the
physical Zen 4 ggml dispatch on the 9950X. This is separate from
the timed preflight. The earlier physical Apple comparison exercised
the original family. The expanded positions have no Apple replication
here.
