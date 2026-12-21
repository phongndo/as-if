# Can source changes avoid the carried scale dependency?

## Pilot

The starting point is the [raw row study](pin-merge-plan.md). Use
the [same files and FP contract](nv-q8-plan.md), with bits of the
eight-lane x86 result observable. Test both matrices on seed 11 from
that study in the hot, single-copy case on z, CPU 14, sibling 30.
Reuse the measured timer, ggml, unchanged row, edited row (`merge`),
matrix (`raw`) and prepacked (`x86`) implementations. The two matrix
cases have different interfaces. Packing is outside the time for `x86`.
The row implementations all use the same indirect call per output.

Starting with the direct kernel at `34f4c7f7`, try a paired conversion
from either two halfword loads or one 32-bit load with an inserted
halfword. The first record contains at least four readable bytes.
Also test conversion of unmodified weight scales through binary16 in
place of a lookup. Compensate the exponent change on the activation
or after the horizontal sum. Try two or one conversion instructions,
narrow or wide scale multiplication and 32- or 64-bit addressing.
Inspect Clang 23.1.5 and GCC 16.2 with the same `-O3 -march=znver5
-fPIC -fno-fast-math -ffp-contract=off -fno-lto` options.

Screen the generated library with SHA-256
`5851202b2acd0adb741ff0d547e5cbece7212a8f9c0038a37ac96133f8db860f`.
Before timing require exact agreement with both the integer reference
and native x86 library on all six inputs. Zero the unused matrix format
in the preflight. Verify the timer loop and row call site. Compare
each alternative with `merge` using the exploratory mode of
[trial.py](trial.py), nine randomized pairs each, including warmup,
calibration, byte poisoning, input checks and host activity gates.
Shuffle comparison order with seed 330 plus the count of 16-element
blocks per row. Retain failures. Rank by the smaller of the two
median baseline/candidate ratios. The screen is for selection only.
Require separate paired blocks, link layouts, additional seeds, and
adversarial numerical tests before a performance claim.

## Second screen

At `3fd2275c`, repeat the hot pilot on seed 11 using library SHA-256
`b1d57d4ba04aad5da4878103e232cf3a490c397de1a6f8fb1a026e44c66d5b9f`.
Use the same two shapes, cores, flags, methods and sample size as above.
Shuffle with seed 733 plus the count of 16-element blocks. Before
timing require the six fixture checks and also twelve synthetic
cancellation tests from `test_fusion.py`, using index pairs (0,0),
(7,6), (29,14), both four-term positions and both orders. Require
bitwise agreement with the x86 order even where Arm differs.

For each compiler compare shifted scales with compensation on the
activation or at the end against `merge` at the row interface.
Include the original source compiled with both compilers, the original
object and native ggml. Compare four-row shifted scales against `raw`.
For prepacked weights use `x86` as the common comparator. Include a
rebuild and two unroll factors (two and four blocks) with the original
masked byte shuffle as a control. Test a repeated table and `vpermb`
to avoid a mask. On top of that change, try adding an integer bias and
subtracting a floating-point constant in place of signed conversion.
Separately try splitting FMA for certified 16- or 32-element runs,
checking eligibility once per activation. Include guard and bias setup
in every matrix call. Select by the smaller median ratio across both
shapes within each interface and compiler. These are exploratory
comparisons, with no speed or portability claim from this screen.

## Third screen

At `3e7d9211` use the same pilot protocol, including the second
screen's preflight and ranking, with seed 1947 plus the block count.
Library SHA-256 is
`21b92ca2b69534fd8432e01974a712c9502b28ed021817d8f5f7e982e6dd939c`.

Both compilers now have their own row and matrix comparators.
For rows, start with shifted scales and compensation on the activation.
Test a two-source qword permutation to assemble low and high halves,
a pair of integer multiply-adds to form the bias, and a byte dot with
negated activations for that bias. Combine each bias change independently
with the permutation. The input contract excludes −128. For matrices
compare shifted scales against the original raw kernel, then compare
the shifted kernel against variants processing four or eight rows at a
time with the two-source permutation, a combined conversion of four
rows' scale bytes, or both. Charge activation setup on every call.

## Matched measurement after selection

The second and third screens motivated this selection on the same
host. Use the [preregistered raw inputs](nv-q8-plan.md), floating-point
environment, warmup, timer, host exclusions and analysis, retaining
the complete x86 eight-lane results. Seeds 29 and 47 and the stream
were withheld from the screens' timing. The six inputs have been
used in earlier studies and share a prompt. There is no claim of an
unseen workload. Repeat each pair with 30 fresh randomized blocks
per seed, width, case and link layout. Calibrate to at least 0.5 ms
per arm, warm once, record per-matrix times and 10,000-resample
percentile intervals. Retain activity exclusions separately.

The primary question is whether `g_grouped` beats `g_raw` for the hot
gate/up call on z. Require the 95% bootstrap lower ratio to exceed one
for each seed in both layouts. The [driver](nv_q8_scale.py) fixes
the complete schedule. The comparisons below include both widths,
both link orders and all three seeds. All other results are descriptive.

| Baseline | Candidate | Weight access and purpose |
| --- | --- | --- |
| `g_raw` | `g_grouped` | Four rows, original scales versus shifted scales converted together and two-source permutation |
| `c_raw` | `c_grouped` | Same source comparison with Clang |
| `ggml` | `g_grouped` | Cost relative to installed row dispatch, including the interface change |
| `g_plain` | `g_interleave` | Same GCC row ABI including activation loads |
| `merge` | `c_interleave` | Same Clang row ABI against the [post-allocation repair](pin-merge-plan.md) |
| `ggml` | `g_interleave` | Installed and local row implementations through one call site |

Use the table for both hot and 64-copy streams. On the hot matrices
also pair `scaled` versus `grouped`, `split` versus `interleave` and
`split` versus `late` within each compiler. Here `split` restores
the power of two on the activation before accumulation. All paths
keep fused arithmetic. Both Clang row permutation variants already
emit the two-source operation, a control for remaining layout effects.

Use [these build rules](nv_q8_scale.mk), Clang 23.1.5 (`c_`) or GCC
16.2.0 (`g_`), the original `znver5` options and 64-byte function
alignment on all new objects. Keep the old dispatcher and the aligned
PinMerge objects intact. Reverse all objects together for the alternate
link. The first clock encloses the indirect repetition loop. All row
wrappers use the same ggml call site. Charge each matrix function for
its per-activation preparation once per input matrix, with neither
weight packing nor cached activation state. The two matrices in a
pair start from identical GGUF bytes. Exclude Q8 encoding, routing,
outer scales and all other model work.

Require `nvfp4-direct`, the synthetic raw cases plus the twelve
cancellations above on both linked layouts, full untimed replay and
the original poison, rotation, substitution and input checks. Require
both orders' independent integer answers to match their physical
packets. Verify linked instruction counts including resolution of the
two GCC matrix helper addresses. Keep pins for both compilers, inputs,
programs and results. Report all admitted comparisons with uncertainty
including slowdowns. Interpret the timing as single-thread dot work.
