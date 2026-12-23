import AsIf.MathCore.ExprelTable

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

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep9_accepts : cellWith span9 (exprelAt span9.n span9.n) 11 span9.skip = true := by decide +kernel
theorem sweep9_needs_exception : cellWith span9 (exprelAt span9.n span9.n) 11 (span9.skip.erase 1526982) = false := by decide +kernel
theorem sweep9_needs_right_exception : cellWith span9 (exprelAt span9.n span9.n) 11 (1526983 :: span9.skip.erase 1526982) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep9_needs_terms : cellWith span9 (exprelAt span9.n 3) 11 span9.skip = false := by decide +kernel

end AsIf.Exprel
