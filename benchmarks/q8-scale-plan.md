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
