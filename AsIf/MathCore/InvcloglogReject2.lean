import AsIf.MathCore.InvcloglogTable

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

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep29_accepts : cellWith span29 (cloglogAt span29.n span29.n 8) 32 span29.skip = true := by decide +kernel
theorem sweep29_needs_exception : cellWith span29 (cloglogAt span29.n span29.n 8) 32 (span29.skip.erase 2122623) = false := by decide +kernel
theorem sweep29_needs_right_exception : cellWith span29 (cloglogAt span29.n span29.n 8) 32 (2122624 :: span29.skip.erase 2122623) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep29_needs_terms : cellWith span29 (cloglogAt span29.n 3 8) 32 span29.skip = false := by decide +kernel

end AsIf.Invcloglog
