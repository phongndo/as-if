import AsIf.MathCore.GeluTanhSweep13

/-! Sweeps of `gelu_tanhf`, part 15. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span141_clear_4 : span141.part (geluAt false span141.n span141.n) 512 128 = true := by decide +kernel
theorem span141_clear_5 : span141.part (geluAt false span141.n span141.n) 640 128 = true := by decide +kernel
theorem span141_clear_6 : span141.part (geluAt false span141.n span141.n) 768 128 = true := by decide +kernel
theorem span141_clear_7 : span141.part (geluAt false span141.n span141.n) 896 128 = true := by decide +kernel
theorem span141_clear_01 : span141.part (geluAt false span141.n span141.n) 0 256 = true :=
  Span.join span141_clear_0 span141_clear_1 rfl rfl
theorem span141_clear_02 : span141.part (geluAt false span141.n span141.n) 0 384 = true :=
  Span.join span141_clear_01 span141_clear_2 rfl rfl
theorem span141_clear_03 : span141.part (geluAt false span141.n span141.n) 0 512 = true :=
  Span.join span141_clear_02 span141_clear_3 rfl rfl
theorem span141_clear_04 : span141.part (geluAt false span141.n span141.n) 0 640 = true :=
  Span.join span141_clear_03 span141_clear_4 rfl rfl
theorem span141_clear_05 : span141.part (geluAt false span141.n span141.n) 0 768 = true :=
  Span.join span141_clear_04 span141_clear_5 rfl rfl
theorem span141_clear_06 : span141.part (geluAt false span141.n span141.n) 0 896 = true :=
  Span.join span141_clear_05 span141_clear_6 rfl rfl
theorem span141_clear : span141.part (geluAt false span141.n span141.n) 0 span141.count = true :=
  Span.join span141_clear_06 span141_clear_7 rfl rfl

end AsIf.GeluTanh
