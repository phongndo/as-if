import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 3. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span4_clear_0 : span4.part (mishAt true span4.n span4.n) 0 226 = true := by decide +kernel
theorem span4_clear_1 : span4.part (mishAt true span4.n span4.n) 226 226 = true := by decide +kernel
theorem span4_clear_2 : span4.part (mishAt true span4.n span4.n) 452 226 = true := by decide +kernel
theorem span4_clear_3 : span4.part (mishAt true span4.n span4.n) 678 226 = true := by decide +kernel
theorem span4_clear_4 : span4.part (mishAt true span4.n span4.n) 904 226 = true := by decide +kernel
theorem span4_clear_5 : span4.part (mishAt true span4.n span4.n) 1130 223 = true := by decide +kernel
theorem span4_clear_01 : span4.part (mishAt true span4.n span4.n) 0 452 = true :=
  Span.join span4_clear_0 span4_clear_1 rfl rfl
theorem span4_clear_02 : span4.part (mishAt true span4.n span4.n) 0 678 = true :=
  Span.join span4_clear_01 span4_clear_2 rfl rfl
theorem span4_clear_03 : span4.part (mishAt true span4.n span4.n) 0 904 = true :=
  Span.join span4_clear_02 span4_clear_3 rfl rfl
theorem span4_clear_04 : span4.part (mishAt true span4.n span4.n) 0 1130 = true :=
  Span.join span4_clear_03 span4_clear_4 rfl rfl
theorem span4_clear : span4.part (mishAt true span4.n span4.n) 0 span4.count = true :=
  Span.join span4_clear_04 span4_clear_5 rfl rfl
theorem span5_clear_0 : span5.part (mishAt true span5.n span5.n) 0 211 = true := by decide +kernel
theorem span5_clear_1 : span5.part (mishAt true span5.n span5.n) 211 211 = true := by decide +kernel
theorem span5_clear_2 : span5.part (mishAt true span5.n span5.n) 422 211 = true := by decide +kernel
theorem span5_clear_3 : span5.part (mishAt true span5.n span5.n) 633 209 = true := by decide +kernel
theorem span5_clear_01 : span5.part (mishAt true span5.n span5.n) 0 422 = true :=
  Span.join span5_clear_0 span5_clear_1 rfl rfl
theorem span5_clear_02 : span5.part (mishAt true span5.n span5.n) 0 633 = true :=
  Span.join span5_clear_01 span5_clear_2 rfl rfl
theorem span5_clear : span5.part (mishAt true span5.n span5.n) 0 span5.count = true :=
  Span.join span5_clear_02 span5_clear_3 rfl rfl
theorem span6_clear : span6.part (mishAt true span6.n span6.n) 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part (mishAt true span7.n span7.n) 0 span7.count = true := by decide +kernel

end AsIf.Mish
