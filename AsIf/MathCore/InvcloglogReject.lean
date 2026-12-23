import AsIf.MathCore.InvcloglogReject2

/-!
The checks behind `invcloglogf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Invcloglog
open MathCore EFT EFT.Lane Grid
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! A sweep needs each exception, and the right one. -/

theorem sweep18_accepts : cellWith span18 (cloglogAt span18.n span18.n 8) 193 span18.skip = true := by decide +kernel
theorem sweep18_needs_exception : cellWith span18 (cloglogAt span18.n span18.n 8) 193 (span18.skip.erase 1583116) = false := by decide +kernel
theorem sweep18_needs_right_exception : cellWith span18 (cloglogAt span18.n span18.n 8) 193 (1583117 :: span18.skip.erase 1583116) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep18_needs_terms : cellWith span18 (cloglogAt span18.n 3 8) 193 span18.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs (cloglogAt 1 12 14) 20 (-10999795) (938033739 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => !hardOk (cloglogAt 1 12 14) x ((as_if_invcloglogf_cr x).toNat + 1) &&
    !hardOk (cloglogAt 1 12 14) x ((as_if_invcloglogf_cr x).toNat - 1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_invcloglogf_cr x) = true := by decide +kernel


/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (spanFits span18 && !spanFits { span18 with rel := span18.rel-1 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span18.sound && !Span.sound { span18 with c0 := span18.c0+1, count := span18.count-1 } &&
    !Span.sound { span18 with count := span18.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range spans.length).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x33000000 0x40400000 && coverOk (spans.eraseIdx i) true 0x33000000 0x42d00000)) = true := by
  decide +kernel

end AsIf.Invcloglog
