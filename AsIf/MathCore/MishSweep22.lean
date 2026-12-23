import AsIf.MathCore.MishSweep4

/-! Sweeps of `mishf`, part 22. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span8_clear_3 : span8.part (mishAt true span8.n span8.n) 726 242 = true := by decide +kernel
theorem span8_clear_4 : span8.part (mishAt true span8.n span8.n) 968 238 = true := by decide +kernel
theorem span8_clear_01 : span8.part (mishAt true span8.n span8.n) 0 484 = true :=
  Span.join span8_clear_0 span8_clear_1 rfl rfl
theorem span8_clear_02 : span8.part (mishAt true span8.n span8.n) 0 726 = true :=
  Span.join span8_clear_01 span8_clear_2 rfl rfl
theorem span8_clear_03 : span8.part (mishAt true span8.n span8.n) 0 968 = true :=
  Span.join span8_clear_02 span8_clear_3 rfl rfl
theorem span8_clear : span8.part (mishAt true span8.n span8.n) 0 span8.count = true :=
  Span.join span8_clear_03 span8_clear_4 rfl rfl

end AsIf.Mish
