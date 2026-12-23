import AsIf.MathCore.SiluTable

/-!
The checks behind `siluf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Silu
open MathCore EFT EFT.Lane Grid
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep17_accepts : cellWith span17 (siluAt true span17.n span17.n) 293 span17.skip = true := by decide +kernel
theorem sweep17_needs_exception : cellWith span17 (siluAt true span17.n span17.n) 293 (span17.skip.erase 2400377) = false := by decide +kernel
theorem sweep17_needs_right_exception : cellWith span17 (siluAt true span17.n span17.n) 293 (2400378 :: span17.skip.erase 2400377) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep17_needs_terms : cellWith span17 (siluAt true span17.n 3) 293 span17.skip = false := by decide +kernel

theorem sweep23_accepts : cellWith span23 (siluAt true span23.n span23.n) 6 span23.skip = true := by decide +kernel
theorem sweep23_needs_exception : cellWith span23 (siluAt true span23.n span23.n) 6 (span23.skip.erase 3234127) = false := by decide +kernel
theorem sweep23_needs_right_exception : cellWith span23 (siluAt true span23.n span23.n) 6 (3234128 :: span23.skip.erase 3234127) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep23_needs_terms : cellWith span23 (siluAt true span23.n 3) 6 span23.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs (siluAt true 1 12) 21 (-14376838) (1005352435 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => !hardOk x (as_if_siluf_cr x + 1#32) && !hardOk x (as_if_siluf_cr x - 1#32)) =
    true := by decide +kernel

/-- The sign is checked. -/
theorem sign_is_checked : (hardWords.all fun x => !hardOk x (as_if_siluf_cr x ^^^ 0x80000000#32)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x x != as_if_siluf_cr x) = true := by decide +kernel


/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (spanFits span17 && !spanFits { span17 with rel := span17.rel-1 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span17.sound && !Span.sound { span17 with c0 := span17.c0+1, count := span17.count-1 } &&
    !Span.sound { span17 with count := span17.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range spans.length).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x33800000 0x418c0000 && coverOk (spans.eraseIdx i) true 0x33800000 0x42de0000)) = true := by
  decide +kernel

end AsIf.Silu
