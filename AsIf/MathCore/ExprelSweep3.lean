import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 3. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span6_clear_0 : span6.part (exprelAt span6.n span6.n) 0 205 = true := by decide +kernel
theorem span6_clear_1 : span6.part (exprelAt span6.n span6.n) 205 205 = true := by decide +kernel
theorem span6_clear_2 : span6.part (exprelAt span6.n span6.n) 410 205 = true := by decide +kernel
theorem span6_clear_3 : span6.part (exprelAt span6.n span6.n) 615 205 = true := by decide +kernel
theorem span6_clear_4 : span6.part (exprelAt span6.n span6.n) 820 205 = true := by decide +kernel
theorem span6_clear_01 : span6.part (exprelAt span6.n span6.n) 0 410 = true :=
  Span.join span6_clear_0 span6_clear_1 rfl rfl
theorem span6_clear_02 : span6.part (exprelAt span6.n span6.n) 0 615 = true :=
  Span.join span6_clear_01 span6_clear_2 rfl rfl
theorem span6_clear_03 : span6.part (exprelAt span6.n span6.n) 0 820 = true :=
  Span.join span6_clear_02 span6_clear_3 rfl rfl
theorem span6_clear : span6.part (exprelAt span6.n span6.n) 0 span6.count = true :=
  Span.join span6_clear_03 span6_clear_4 rfl rfl
theorem span7_clear_0 : span7.part (exprelAt span7.n span7.n) 0 171 = true := by decide +kernel
theorem span7_clear_1 : span7.part (exprelAt span7.n span7.n) 171 171 = true := by decide +kernel
theorem span7_clear_2 : span7.part (exprelAt span7.n span7.n) 342 171 = true := by decide +kernel
theorem span7_clear_01 : span7.part (exprelAt span7.n span7.n) 0 342 = true :=
  Span.join span7_clear_0 span7_clear_1 rfl rfl
theorem span7_clear : span7.part (exprelAt span7.n span7.n) 0 span7.count = true :=
  Span.join span7_clear_01 span7_clear_2 rfl rfl
theorem span8_clear_0 : span8.part (exprelAt span8.n span8.n) 0 171 = true := by decide +kernel
theorem span8_clear_1 : span8.part (exprelAt span8.n span8.n) 171 171 = true := by decide +kernel
theorem span8_clear_2 : span8.part (exprelAt span8.n span8.n) 342 171 = true := by decide +kernel
theorem span8_clear_01 : span8.part (exprelAt span8.n span8.n) 0 342 = true :=
  Span.join span8_clear_0 span8_clear_1 rfl rfl
theorem span8_clear : span8.part (exprelAt span8.n span8.n) 0 span8.count = true :=
  Span.join span8_clear_01 span8_clear_2 rfl rfl
theorem span9_clear : span9.part (exprelAt span9.n span9.n) 0 span9.count = true := by decide +kernel
theorem span10_clear : span10.part (exprelAt span10.n span10.n) 0 span10.count = true := by decide +kernel
theorem span11_clear : span11.part (exprelAt span11.n span11.n) 0 span11.count = true := by decide +kernel
theorem span12_clear : span12.part (exprelAt span12.n span12.n) 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part (exprelAt span13.n span13.n) 0 span13.count = true := by decide +kernel
theorem span14_clear : span14.part (exprelAt span14.n span14.n) 0 span14.count = true := by decide +kernel
theorem span15_clear : span15.part (exprelAt span15.n span15.n) 0 span15.count = true := by decide +kernel
theorem span16_clear : span16.part (exprelAt span16.n span16.n) 0 span16.count = true := by decide +kernel
theorem span17_clear : span17.part (exprelAt span17.n span17.n) 0 span17.count = true := by decide +kernel
theorem span18_clear : span18.part (exprelAt span18.n span18.n) 0 span18.count = true := by decide +kernel

end AsIf.Exprel
