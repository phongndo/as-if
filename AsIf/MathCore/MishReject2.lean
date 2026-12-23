import AsIf.MathCore.MishTable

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

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep14_accepts : cellWith span14 (mishAt true span14.n span14.n) 7 span14.skip = true := by decide +kernel
theorem sweep14_needs_exception : cellWith span14 (mishAt true span14.n span14.n) 7 (span14.skip.erase 1907434) = false := by decide +kernel
theorem sweep14_needs_right_exception : cellWith span14 (mishAt true span14.n span14.n) 7 (1907435 :: span14.skip.erase 1907434) = false := by decide +kernel

/-- With 2 terms the error bound of the series is too large. -/
theorem sweep14_needs_terms : cellWith span14 (mishAt true span14.n 2) 7 span14.skip = false := by decide +kernel

end AsIf.Mish
