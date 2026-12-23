import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 2. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span1_clear_0 : span1.part (mishAt true span1.n span1.n) 0 250 = true := by decide +kernel
theorem span1_clear_1 : span1.part (mishAt true span1.n span1.n) 250 250 = true := by decide +kernel
theorem span1_clear_2 : span1.part (mishAt true span1.n span1.n) 500 250 = true := by decide +kernel
theorem span1_clear_3 : span1.part (mishAt true span1.n span1.n) 750 250 = true := by decide +kernel
theorem span1_clear_4 : span1.part (mishAt true span1.n span1.n) 1000 250 = true := by decide +kernel
theorem span1_clear_5 : span1.part (mishAt true span1.n span1.n) 1250 250 = true := by decide +kernel
theorem span1_clear_6 : span1.part (mishAt true span1.n span1.n) 1500 250 = true := by decide +kernel
theorem span1_clear_7 : span1.part (mishAt true span1.n span1.n) 1750 250 = true := by decide +kernel
theorem span1_clear_8 : span1.part (mishAt true span1.n span1.n) 2000 250 = true := by decide +kernel
theorem span1_clear_9 : span1.part (mishAt true span1.n span1.n) 2250 250 = true := by decide +kernel
theorem span1_clear_10 : span1.part (mishAt true span1.n span1.n) 2500 243 = true := by decide +kernel
theorem span1_clear_01 : span1.part (mishAt true span1.n span1.n) 0 500 = true :=
  Span.join span1_clear_0 span1_clear_1 rfl rfl
theorem span1_clear_02 : span1.part (mishAt true span1.n span1.n) 0 750 = true :=
  Span.join span1_clear_01 span1_clear_2 rfl rfl
theorem span1_clear_03 : span1.part (mishAt true span1.n span1.n) 0 1000 = true :=
  Span.join span1_clear_02 span1_clear_3 rfl rfl
theorem span1_clear_04 : span1.part (mishAt true span1.n span1.n) 0 1250 = true :=
  Span.join span1_clear_03 span1_clear_4 rfl rfl
theorem span1_clear_05 : span1.part (mishAt true span1.n span1.n) 0 1500 = true :=
  Span.join span1_clear_04 span1_clear_5 rfl rfl
theorem span1_clear_06 : span1.part (mishAt true span1.n span1.n) 0 1750 = true :=
  Span.join span1_clear_05 span1_clear_6 rfl rfl
theorem span1_clear_07 : span1.part (mishAt true span1.n span1.n) 0 2000 = true :=
  Span.join span1_clear_06 span1_clear_7 rfl rfl
theorem span1_clear_08 : span1.part (mishAt true span1.n span1.n) 0 2250 = true :=
  Span.join span1_clear_07 span1_clear_8 rfl rfl
theorem span1_clear_09 : span1.part (mishAt true span1.n span1.n) 0 2500 = true :=
  Span.join span1_clear_08 span1_clear_9 rfl rfl
theorem span1_clear : span1.part (mishAt true span1.n span1.n) 0 span1.count = true :=
  Span.join span1_clear_09 span1_clear_10 rfl rfl
theorem span2_clear : span2.part (mishAt true span2.n span2.n) 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part (mishAt true span3.n span3.n) 0 span3.count = true := by decide +kernel

end AsIf.Mish
