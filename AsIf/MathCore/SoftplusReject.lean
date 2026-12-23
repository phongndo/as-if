import AsIf.MathCore.SoftplusTable

/-!
The checks behind `softplusf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Softplus
open MathCore EFT EFT.Lane Grid
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep7_accepts : cellWith span7 (softplusAt span7.n 6 8) 1004 span7.skip = true := by decide +kernel
theorem sweep7_needs_exception : cellWith span7 (softplusAt span7.n 6 8) 1004 (span7.skip.erase 8232491) = false := by decide +kernel
theorem sweep7_needs_right_exception : cellWith span7 (softplusAt span7.n 6 8) 1004 (8232492 :: span7.skip.erase 8232491) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep7_needs_terms : cellWith span7 (softplusAt span7.n 3 8) 1004 span7.skip = false := by decide +kernel

theorem sweep8_accepts : cellWith span8 (softplusAt span8.n 6 8) 25 span8.skip = true := by decide +kernel
theorem sweep8_needs_exception : cellWith span8 (softplusAt span8.n 6 8) 25 (span8.skip.erase 3278317) = false := by decide +kernel
theorem sweep8_needs_right_exception : cellWith span8 (softplusAt span8.n 6 8) 25 (3278318 :: span8.skip.erase 3278317) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep8_needs_terms : cellWith span8 (softplusAt span8.n 3 8) 25 span8.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs softplusOne 22 (-8544724) (1039860331 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => !hardOk softplusOne x ((as_if_softplusf_cr x).toNat + 1) &&
    !hardOk softplusOne x ((as_if_softplusf_cr x).toNat - 1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => ordinary x != as_if_softplusf_cr x) = true := by decide +kernel


/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (spanFits span7 && !spanFits { span7 with rel := span7.rel-1 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span7.sound && !Span.sound { span7 with c0 := span7.c0+1, count := span7.count-1 } &&
    !Span.sound { span7 with count := span7.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range spans.length).all fun i =>
    !(coverOk (spans.eraseIdx i) false 0x32000000 0x418c0000 && coverOk (spans.eraseIdx i) true 0x32000000 0x42180000)) = true := by
  decide +kernel

/-! The part next to `expf`. -/

theorem low_accepts : cellWith low0 (softplusAt low0.n 6 8) 931 low0.skip = true := by decide +kernel
theorem low_needs_exception : cellWith low0 (softplusAt low0.n 6 8) 931 (low0.skip.erase 1906791) = false := by decide +kernel
theorem same_is_exact : ((List.range 3).map fun d => sameAt low0.g (low0.lo + 1906791) (0x000f6dcd#32 + BitVec.ofNat 32 d)) =
    [false, true, false] := by decide +kernel

end AsIf.Softplus
