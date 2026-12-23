import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 4. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span5_clear_0 : span5.part (cloglogAt span5.n span5.n 8) 0 227 = true := by decide +kernel
theorem span5_clear_1 : span5.part (cloglogAt span5.n span5.n 8) 227 227 = true := by decide +kernel
theorem span5_clear_2 : span5.part (cloglogAt span5.n span5.n 8) 454 227 = true := by decide +kernel
theorem span5_clear_3 : span5.part (cloglogAt span5.n span5.n 8) 681 225 = true := by decide +kernel
theorem span5_clear_01 : span5.part (cloglogAt span5.n span5.n 8) 0 454 = true :=
  Span.join span5_clear_0 span5_clear_1 rfl rfl
theorem span5_clear_02 : span5.part (cloglogAt span5.n span5.n 8) 0 681 = true :=
  Span.join span5_clear_01 span5_clear_2 rfl rfl
theorem span5_clear : span5.part (cloglogAt span5.n span5.n 8) 0 span5.count = true :=
  Span.join span5_clear_02 span5_clear_3 rfl rfl
theorem span6_clear_0 : span6.part (cloglogAt span6.n span6.n 8) 0 205 = true := by decide +kernel
theorem span6_clear_1 : span6.part (cloglogAt span6.n span6.n 8) 205 205 = true := by decide +kernel
theorem span6_clear_2 : span6.part (cloglogAt span6.n span6.n 8) 410 205 = true := by decide +kernel
theorem span6_clear_3 : span6.part (cloglogAt span6.n span6.n 8) 615 205 = true := by decide +kernel
theorem span6_clear_4 : span6.part (cloglogAt span6.n span6.n 8) 820 205 = true := by decide +kernel
theorem span6_clear_01 : span6.part (cloglogAt span6.n span6.n 8) 0 410 = true :=
  Span.join span6_clear_0 span6_clear_1 rfl rfl
theorem span6_clear_02 : span6.part (cloglogAt span6.n span6.n 8) 0 615 = true :=
  Span.join span6_clear_01 span6_clear_2 rfl rfl
theorem span6_clear_03 : span6.part (cloglogAt span6.n span6.n 8) 0 820 = true :=
  Span.join span6_clear_02 span6_clear_3 rfl rfl
theorem span6_clear : span6.part (cloglogAt span6.n span6.n 8) 0 span6.count = true :=
  Span.join span6_clear_03 span6_clear_4 rfl rfl
theorem span7_clear_0 : span7.part (cloglogAt span7.n span7.n 8) 0 189 = true := by decide +kernel
theorem span7_clear_1 : span7.part (cloglogAt span7.n span7.n 8) 189 188 = true := by decide +kernel
theorem span7_clear : span7.part (cloglogAt span7.n span7.n 8) 0 span7.count = true :=
  Span.join span7_clear_0 span7_clear_1 rfl rfl
theorem span8_clear : span8.part (cloglogAt span8.n span8.n 8) 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part (cloglogAt span9.n span9.n 8) 0 span9.count = true := by decide +kernel
theorem span10_clear_0 : span10.part (cloglogAt span10.n span10.n 8) 0 216 = true := by decide +kernel
theorem span10_clear_1 : span10.part (cloglogAt span10.n span10.n 8) 216 216 = true := by decide +kernel
theorem span10_clear_2 : span10.part (cloglogAt span10.n span10.n 8) 432 215 = true := by decide +kernel
theorem span10_clear_01 : span10.part (cloglogAt span10.n span10.n 8) 0 432 = true :=
  Span.join span10_clear_0 span10_clear_1 rfl rfl
theorem span10_clear : span10.part (cloglogAt span10.n span10.n 8) 0 span10.count = true :=
  Span.join span10_clear_01 span10_clear_2 rfl rfl

end AsIf.Invcloglog
