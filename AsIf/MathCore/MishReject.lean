import AsIf.MathCore.MishReject2

/-!
The checks behind `mishf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Mish
open MathCore EFT EFT.Lane Grid
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! A sweep needs each exception, and the right one. -/

theorem sweep11_accepts : cellWith span11 (mishAt true span11.n span11.n) 977 span11.skip = true := by decide +kernel
theorem sweep11_needs_exception : cellWith span11 (mishAt true span11.n span11.n) 977 (span11.skip.erase 8010688) = false := by decide +kernel
theorem sweep11_needs_right_exception : cellWith span11 (mishAt true span11.n span11.n) 977 (8010689 :: span11.skip.erase 8010688) = false := by decide +kernel

/-- With 2 terms the error bound of the series is too large. -/
theorem sweep11_needs_terms : cellWith span11 (mishAt true span11.n 2) 977 span11.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs (mishAt true 1 12) 22 (-8766527) (1048080458 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => !hardOk x (as_if_mishf_cr x + 1#32) && !hardOk x (as_if_mishf_cr x - 1#32)) =
    true := by decide +kernel

/-- The sign is checked. -/
theorem sign_is_checked : (hardWords.all fun x => !hardOk x (as_if_mishf_cr x ^^^ 0x80000000#32)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_mishf_cr x) = true := by decide +kernel


/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (spanFits span11 && !spanFits { span11 with rel := span11.rel-1 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span11.sound && !Span.sound { span11 with c0 := span11.c0+1, count := span11.count-1 } &&
    !Span.sound { span11 with count := span11.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed_0 : ((List.range' 0 64).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x30000000 0x41280000 && coverOk (spans.eraseIdx i) true 0x30000000 0x42de0000)) = true := by
  decide +kernel
theorem every_range_is_needed_1 : ((List.range' 64 64).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x30000000 0x41280000 && coverOk (spans.eraseIdx i) true 0x30000000 0x42de0000)) = true := by
  decide +kernel
theorem every_range_is_needed_2 : ((List.range' 128 63).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x30000000 0x41280000 && coverOk (spans.eraseIdx i) true 0x30000000 0x42de0000)) = true := by
  decide +kernel

end AsIf.Mish
