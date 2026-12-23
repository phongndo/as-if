import AsIf.MathCore.Sigmoid1Table

/-!
The checks behind `sigmoidf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Sigmoid1
open MathCore EFT EFT.Lane Grid

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep11_accepts : cellWith span11 (sigmoidAt span11.n span11.n) 924 span11.skip = true := by decide +kernel
theorem sweep11_needs_exception : cellWith span11 (sigmoidAt span11.n span11.n) 924 (span11.skip.erase 7573963) = false := by decide +kernel
theorem sweep11_needs_right_exception : cellWith span11 (sigmoidAt span11.n span11.n) 924 (7573964 :: span11.skip.erase 7573963) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep11_needs_terms : cellWith span11 (sigmoidAt span11.n 3) 924 span11.skip = false := by decide +kernel

theorem sweep14_accepts : cellWith span14 (sigmoidAt span14.n span14.n) 25 span14.skip = true := by decide +kernel
theorem sweep14_needs_exception : cellWith span14 (sigmoidAt span14.n span14.n) 25 (span14.skip.erase 6724399) = false := by decide +kernel
theorem sweep14_needs_right_exception : cellWith span14 (sigmoidAt span14.n span14.n) 25 (6724400 :: span14.skip.erase 6724399) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep14_needs_terms : cellWith span14 (sigmoidAt span14.n 3) 25 span14.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs (sigmoidAt 1 12) 21 (-9203252) (1011416557 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => !hardOk (sigmoidAt 1 12) x ((as_if_sigmoidf_cr x).toNat + 1) &&
    !hardOk (sigmoidAt 1 12) x ((as_if_sigmoidf_cr x).toNat - 1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome 0x3f800000#32 x != as_if_sigmoidf_cr x) = true := by decide +kernel


/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (spanFits span11 && !spanFits { span11 with rel := span11.rel-1 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span11.sound && !Span.sound { span11 with c0 := span11.c0+1, count := span11.count-1 } &&
    !Span.sound { span11 with count := span11.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range spans.length).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x3a000000 0x418c0000 && coverOk (spans.eraseIdx i) true 0x3a000000 0x42d00000)) = true := by
  decide +kernel

end AsIf.Sigmoid1
