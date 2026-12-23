import AsIf.MathCore.GeluTanhReject2

/-!
The checks behind `gelu_tanhf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.GeluTanh
open MathCore EFT EFT.Lane Grid
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! A sweep needs each exception, and the right one. -/

theorem sweep50_accepts : cellWith span50 (geluAt true span50.n span50.n) 38 span50.skip = true := by decide +kernel
theorem sweep50_needs_exception : cellWith span50 (geluAt true span50.n span50.n) 38 (span50.skip.erase 157494) = false := by decide +kernel
theorem sweep50_needs_right_exception : cellWith span50 (geluAt true span50.n span50.n) 38 (157495 :: span50.skip.erase 157494) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep50_needs_terms : cellWith span50 (geluAt true span50.n 3) 38 span50.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs (geluAt true 1 12) 21 (-14522569) (667602965 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => !hardOk x (as_if_gelu_tanhf_cr x + 1#32) && !hardOk x (as_if_gelu_tanhf_cr x - 1#32)) =
    true := by decide +kernel

/-- The sign is checked. -/
theorem sign_is_checked : (hardWords.all fun x => !hardOk x (as_if_gelu_tanhf_cr x ^^^ 0x80000000#32)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_gelu_tanhf_cr x) = true := by decide +kernel


/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (spanFits span50 && !spanFits { span50 with rel := span50.rel-1 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span50.sound && !Span.sound { span50 with c0 := span50.c0+1, count := span50.count-1 } &&
    !Span.sound { span50 with count := span50.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed_0 : ((List.range' 0 64).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x33000000 0x40e00000 && coverOk (spans.eraseIdx i) true 0x33000000 0x41400000)) = true := by
  decide +kernel
theorem every_range_is_needed_1 : ((List.range' 64 64).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x33000000 0x40e00000 && coverOk (spans.eraseIdx i) true 0x33000000 0x41400000)) = true := by
  decide +kernel
theorem every_range_is_needed_2 : ((List.range' 128 64).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x33000000 0x40e00000 && coverOk (spans.eraseIdx i) true 0x33000000 0x41400000)) = true := by
  decide +kernel

end AsIf.GeluTanh
