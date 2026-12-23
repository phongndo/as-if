import AsIf.MathCore.GeluTanhSweep8

/-! Sweeps of `gelu_tanhf`, part 14. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span140_clear_3 : span140.part (geluAt false span140.n span140.n) 768 256 = true := by decide +kernel
theorem span140_clear_4 : span140.part (geluAt false span140.n span140.n) 1024 256 = true := by decide +kernel
theorem span140_clear_5 : span140.part (geluAt false span140.n span140.n) 1280 256 = true := by decide +kernel
theorem span140_clear_01 : span140.part (geluAt false span140.n span140.n) 0 512 = true :=
  Span.join span140_clear_0 span140_clear_1 rfl rfl
theorem span140_clear_02 : span140.part (geluAt false span140.n span140.n) 0 768 = true :=
  Span.join span140_clear_01 span140_clear_2 rfl rfl
theorem span140_clear_03 : span140.part (geluAt false span140.n span140.n) 0 1024 = true :=
  Span.join span140_clear_02 span140_clear_3 rfl rfl
theorem span140_clear_04 : span140.part (geluAt false span140.n span140.n) 0 1280 = true :=
  Span.join span140_clear_03 span140_clear_4 rfl rfl
theorem span140_clear : span140.part (geluAt false span140.n span140.n) 0 span140.count = true :=
  Span.join span140_clear_04 span140_clear_5 rfl rfl

end AsIf.GeluTanh
