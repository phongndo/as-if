import AsIf.MathCore.ExprelReject2

/-!
The checks behind `exprelf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Exprel
open MathCore EFT EFT.Lane Grid
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! A sweep needs each exception, and the right one. -/

theorem sweep72_accepts : cellWith span72 (exprelAt span72.n span72.n) 345 span72.skip = true := by decide +kernel
theorem sweep72_needs_exception : cellWith span72 (exprelAt span72.n span72.n) 345 (span72.skip.erase 2830530) = false := by decide +kernel
theorem sweep72_needs_right_exception : cellWith span72 (exprelAt span72.n span72.n) 345 (2830531 :: span72.skip.erase 2830530) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep72_needs_terms : cellWith span72 (exprelAt span72.n 3) 345 span72.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs (exprelAt 1 12) 23 (15413442) (1077406705 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => !hardOk (exprelAt 1 12) x ((as_if_exprelf_cr x).toNat + 1) &&
    !hardOk (exprelAt 1 12) x ((as_if_exprelf_cr x).toNat - 1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => cond (Nat.blt (x.toNat % 2^31) 0x3d000000) (near x) (outcome x) != as_if_exprelf_cr x) =
    true := by decide +kernel


/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (spanFits span72 && !spanFits { span72 with rel := span72.rel-4096 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span72.sound && !Span.sound { span72 with c0 := span72.c0+1, count := span72.count-1 } &&
    !Span.sound { span72 with count := span72.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range spans.length).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x33000000 0x42ba999a && coverOk (spans.eraseIdx i) true 0x33000000 0x42080000)) = true := by
  decide +kernel

/-- The quotient `-1/x` alone is wrong where the C code takes the word below it. -/
theorem quotient_needs_rule : ([-15732721, -15739451, -15793935, -16527927, -16646655, -16777215].all fun s => let x := AsIf.Exp.wordOf 19 s
    pointIs (exprelAt 1 12) 19 s (outcome x).toNat && !pointIs (exprelAt 1 12) 19 s (fdiv 0xbf800000#32 x).toNat) = true := by decide +kernel

end AsIf.Exprel
