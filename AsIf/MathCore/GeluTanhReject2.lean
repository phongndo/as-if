import AsIf.MathCore.GeluTanhTable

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

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem sweep76_accepts : cellWith span76 (geluAt true span76.n span76.n) 1 span76.skip = true := by decide +kernel
theorem sweep76_needs_exception : cellWith span76 (geluAt true span76.n span76.n) 1 (span76.skip.erase 471405) = false := by decide +kernel
theorem sweep76_needs_right_exception : cellWith span76 (geluAt true span76.n span76.n) 1 (471406 :: span76.skip.erase 471405) = false := by decide +kernel

/-- With 3 terms the error bound of the series is too large. -/
theorem sweep76_needs_terms : cellWith span76 (geluAt true span76.n 3) 1 span76.skip = false := by decide +kernel

end AsIf.GeluTanh
