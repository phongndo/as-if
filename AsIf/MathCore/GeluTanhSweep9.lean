import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 9. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span142_clear_0 : span142.part (geluAt false span142.n span142.n) 0 256 = true := by decide +kernel
theorem span142_clear_1 : span142.part (geluAt false span142.n span142.n) 256 256 = true := by decide +kernel
theorem span142_clear_2 : span142.part (geluAt false span142.n span142.n) 512 256 = true := by decide +kernel
theorem span142_clear_3 : span142.part (geluAt false span142.n span142.n) 768 256 = true := by decide +kernel
theorem span142_clear_01 : span142.part (geluAt false span142.n span142.n) 0 512 = true :=
  Span.join span142_clear_0 span142_clear_1 rfl rfl
theorem span142_clear_02 : span142.part (geluAt false span142.n span142.n) 0 768 = true :=
  Span.join span142_clear_01 span142_clear_2 rfl rfl
theorem span142_clear : span142.part (geluAt false span142.n span142.n) 0 span142.count = true :=
  Span.join span142_clear_02 span142_clear_3 rfl rfl
theorem span143_clear_0 : span143.part (geluAt false span143.n span143.n) 0 256 = true := by decide +kernel
theorem span143_clear_1 : span143.part (geluAt false span143.n span143.n) 256 256 = true := by decide +kernel
theorem span143_clear_2 : span143.part (geluAt false span143.n span143.n) 512 256 = true := by decide +kernel
theorem span143_clear_3 : span143.part (geluAt false span143.n span143.n) 768 256 = true := by decide +kernel
theorem span143_clear_01 : span143.part (geluAt false span143.n span143.n) 0 512 = true :=
  Span.join span143_clear_0 span143_clear_1 rfl rfl
theorem span143_clear_02 : span143.part (geluAt false span143.n span143.n) 0 768 = true :=
  Span.join span143_clear_01 span143_clear_2 rfl rfl
theorem span143_clear : span143.part (geluAt false span143.n span143.n) 0 span143.count = true :=
  Span.join span143_clear_02 span143_clear_3 rfl rfl
theorem span144_clear_0 : span144.part (geluAt false span144.n span144.n) 0 8 = true := by decide +kernel
theorem span144_clear_1 : span144.part (geluAt false span144.n span144.n) 8 8 = true := by decide +kernel
theorem span144_clear_2 : span144.part (geluAt false span144.n span144.n) 16 8 = true := by decide +kernel
theorem span144_clear_3 : span144.part (geluAt false span144.n span144.n) 24 8 = true := by decide +kernel
theorem span144_clear_01 : span144.part (geluAt false span144.n span144.n) 0 16 = true :=
  Span.join span144_clear_0 span144_clear_1 rfl rfl
theorem span144_clear_02 : span144.part (geluAt false span144.n span144.n) 0 24 = true :=
  Span.join span144_clear_01 span144_clear_2 rfl rfl
theorem span144_clear : span144.part (geluAt false span144.n span144.n) 0 span144.count = true :=
  Span.join span144_clear_02 span144_clear_3 rfl rfl
theorem span145_clear_0 : span145.part (geluAt false span145.n span145.n) 0 8 = true := by decide +kernel
theorem span145_clear_1 : span145.part (geluAt false span145.n span145.n) 8 8 = true := by decide +kernel
theorem span145_clear : span145.part (geluAt false span145.n span145.n) 0 span145.count = true :=
  Span.join span145_clear_0 span145_clear_1 rfl rfl

end AsIf.GeluTanh
