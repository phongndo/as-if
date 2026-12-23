import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 7. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span26_clear_0 : span26.part (cloglogAt span26.n span26.n 8) 0 174 = true := by decide +kernel
theorem span26_clear_1 : span26.part (cloglogAt span26.n span26.n 8) 174 173 = true := by decide +kernel
theorem span26_clear : span26.part (cloglogAt span26.n span26.n 8) 0 span26.count = true :=
  Span.join span26_clear_0 span26_clear_1 rfl rfl
theorem span27_clear_0 : span27.part (cloglogAt span27.n span27.n 8) 0 178 = true := by decide +kernel
theorem span27_clear_1 : span27.part (cloglogAt span27.n span27.n 8) 178 178 = true := by decide +kernel
theorem span27_clear : span27.part (cloglogAt span27.n span27.n 8) 0 span27.count = true :=
  Span.join span27_clear_0 span27_clear_1 rfl rfl
theorem span28_clear : span28.part (cloglogAt span28.n span28.n 8) 0 span28.count = true := by decide +kernel
theorem span29_clear_0 : span29.part (cloglogAt span29.n span29.n 8) 0 27 = true := by decide +kernel
theorem span29_clear_1 : span29.part (cloglogAt span29.n span29.n 8) 27 27 = true := by decide +kernel
theorem span29_clear_2 : span29.part (cloglogAt span29.n span29.n 8) 54 25 = true := by decide +kernel
theorem span29_clear_01 : span29.part (cloglogAt span29.n span29.n 8) 0 54 = true :=
  Span.join span29_clear_0 span29_clear_1 rfl rfl
theorem span29_clear : span29.part (cloglogAt span29.n span29.n 8) 0 span29.count = true :=
  Span.join span29_clear_01 span29_clear_2 rfl rfl
theorem span30_clear_0 : span30.part (cloglogAt span30.n span30.n 8) 0 199 = true := by decide +kernel
theorem span30_clear_1 : span30.part (cloglogAt span30.n span30.n 8) 199 198 = true := by decide +kernel
theorem span30_clear : span30.part (cloglogAt span30.n span30.n 8) 0 span30.count = true :=
  Span.join span30_clear_0 span30_clear_1 rfl rfl
theorem span31_clear_0 : span31.part (cloglogAt span31.n span31.n 8) 0 7 = true := by decide +kernel
theorem span31_clear_1 : span31.part (cloglogAt span31.n span31.n 8) 7 7 = true := by decide +kernel
theorem span31_clear_2 : span31.part (cloglogAt span31.n span31.n 8) 14 6 = true := by decide +kernel
theorem span31_clear_01 : span31.part (cloglogAt span31.n span31.n 8) 0 14 = true :=
  Span.join span31_clear_0 span31_clear_1 rfl rfl
theorem span31_clear : span31.part (cloglogAt span31.n span31.n 8) 0 span31.count = true :=
  Span.join span31_clear_01 span31_clear_2 rfl rfl
theorem span32_clear_0 : span32.part (cloglogAt span32.n span32.n 8) 0 7 = true := by decide +kernel
theorem span32_clear_1 : span32.part (cloglogAt span32.n span32.n 8) 7 7 = true := by decide +kernel
theorem span32_clear : span32.part (cloglogAt span32.n span32.n 8) 0 span32.count = true :=
  Span.join span32_clear_0 span32_clear_1 rfl rfl
theorem span33_clear : span33.part (cloglogAt span33.n span33.n 8) 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part (cloglogAt span34.n span34.n 8) 0 span34.count = true := by decide +kernel
theorem span35_clear : span35.part (cloglogAt span35.n span35.n 8) 0 span35.count = true := by decide +kernel
theorem span36_clear_0 : span36.part (cloglogAt span36.n span36.n 8) 0 9 = true := by decide +kernel
theorem span36_clear_1 : span36.part (cloglogAt span36.n span36.n 8) 9 8 = true := by decide +kernel
theorem span36_clear : span36.part (cloglogAt span36.n span36.n 8) 0 span36.count = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span37_clear_0 : span37.part (cloglogAt span37.n span37.n 8) 0 9 = true := by decide +kernel
theorem span37_clear_1 : span37.part (cloglogAt span37.n span37.n 8) 9 8 = true := by decide +kernel
theorem span37_clear : span37.part (cloglogAt span37.n span37.n 8) 0 span37.count = true :=
  Span.join span37_clear_0 span37_clear_1 rfl rfl

end AsIf.Invcloglog
