import AsIf.MathCore.LogcoshTable
import AsIf.MathCore.LogcoshNear
import AsIf.MathCore.LogcoshLog
import AsIf.MathCore.LogcoshLow
import AsIf.MathCore.LogcoshFar

/-!
The checks behind `logcoshf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Logcosh
open MathCore EFT EFT.Lane Grid
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep66_accepts : cellWith span66 (makeAt span66.g span66.n 6 8) 17 span66.skip = true := by decide +kernel
theorem sweep66_needs_exception : cellWith span66 (makeAt span66.g span66.n 6 8) 17 (span66.skip.erase 133964) = false := by decide +kernel
theorem sweep66_needs_right_exception : cellWith span66 (makeAt span66.g span66.n 6 8) 17 (133965 :: span66.skip.erase 133964) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep66_needs_terms : cellWith span66 (makeAt span66.g 3 6 8) 17 span66.skip = false := by decide +kernel

theorem sweep10_accepts : cellWith span10 (makeAt span10.g span10.n 6 8) 1 span10.skip = true := by decide +kernel
theorem sweep10_needs_exception : cellWith span10 (makeAt span10.g span10.n 6 8) 1 (span10.skip.erase 245188) = false := by decide +kernel
theorem sweep10_needs_right_exception : cellWith span10 (makeAt span10.g span10.n 6 8) 1 (245189 :: span10.skip.erase 245188) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep10_needs_terms : cellWith span10 (makeAt span10.g 3 6 8) 1 span10.skip = false := by decide +kernel

/-! A single input: the neighbours of the result are rejected. -/

theorem point_is_exact : ((List.range 5).map fun d => pointIs (pointAt span66.g) 26 (10863251) (1012251255 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_rejects_above : (hardMags.all fun x => !hardOk (pointAt (scaleOf x)) x ((as_if_logcoshf_cr x).toNat + 1)) = true := by
  decide +kernel

theorem table_rejects_below : (hardMags.all fun x => !hardOk (pointAt (scaleOf x)) x ((as_if_logcoshf_cr x).toNat - 1)) = true := by
  decide +kernel

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem table_is_needed : (hardMags.all fun x => fastN x fun y => y != (as_if_logcoshf_cr x).toNat) = true := by decide +kernel

/-! The ranges. -/

/-- A separation below the error bound does not fit. It is rounded up to a multiple of `2^32`. -/
theorem separation_is_checked : (spanFits span84 && !spanFits { span84 with rel := span84.rel - 2^32 }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span66.sound && !Span.sound { span66 with c0 := span66.c0+1, count := span66.count-1 } &&
    !Span.sound { span66 with count := span66.count-1 }) = true := by decide +kernel

open Program Hyp

/-- No range may be missing. -/
def neededFrom (i n : Nat) : Bool := (List.range n).all fun j => !coverOk (spans.eraseIdx (i+j)) false 0x34000000 0x41900000

theorem every_range_is_needed0 : neededFrom 0 28 = true := by decide +kernel
theorem every_range_is_needed1 : neededFrom 28 28 = true := by decide +kernel
theorem every_range_is_needed2 : neededFrom 56 28 = true := by decide +kernel
theorem every_range_is_needed3 : (Nat.beq spans.length 112 && neededFrom 84 28) = true := by decide +kernel

/-! The polynomial below `1/8`, and the table of the logarithm. -/

/-- The analysis of the polynomial with other coefficients and another bound. -/
noncomputable def productWith (C : List Nat) (gap : Nat) : Bool := check (2^90) program (start 154 130)
  (closeNeg (2^90) (gap*2^106) (2^160*51/100) 55 58 59 C false)

theorem product_accepts : productWith sizes 260 = true := analysis
theorem product_bound_is_needed : productWith sizes 40 = false := by decide +kernel

/-- One coefficient is off by `2^-32`. -/
theorem product_needs_coefficients : productWith (sizes.set 2 (sizes.getD 2 0 + 2^68)) 260 = false := by decide +kernel

/-- Another entry of the table, or an error in its low word. -/
theorem center_is_checked : (centerFine 3 (center 3) && !centerFine 3 (center 4) &&
    !centerFine 3 ⟨(center 3).hi, (center 3).lo + 0x100000#32⟩) = true := by decide +kernel

end AsIf.Logcosh
