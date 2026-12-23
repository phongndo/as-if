import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 7. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span44_clear_0 : span44.part (siluAt true span44.n span44.n) 0 9 = true := by decide +kernel
theorem span44_clear_1 : span44.part (siluAt true span44.n span44.n) 9 8 = true := by decide +kernel
theorem span44_clear : span44.part (siluAt true span44.n span44.n) 0 span44.count = true :=
  Span.join span44_clear_0 span44_clear_1 rfl rfl
theorem span45_clear_0 : span45.part (siluAt true span45.n span45.n) 0 9 = true := by decide +kernel
theorem span45_clear_1 : span45.part (siluAt true span45.n span45.n) 9 8 = true := by decide +kernel
theorem span45_clear : span45.part (siluAt true span45.n span45.n) 0 span45.count = true :=
  Span.join span45_clear_0 span45_clear_1 rfl rfl
theorem span46_clear_0 : span46.part (siluAt true span46.n span46.n) 0 9 = true := by decide +kernel
theorem span46_clear_1 : span46.part (siluAt true span46.n span46.n) 9 8 = true := by decide +kernel
theorem span46_clear : span46.part (siluAt true span46.n span46.n) 0 span46.count = true :=
  Span.join span46_clear_0 span46_clear_1 rfl rfl
theorem span47_clear_0 : span47.part (siluAt true span47.n span47.n) 0 9 = true := by decide +kernel
theorem span47_clear_1 : span47.part (siluAt true span47.n span47.n) 9 8 = true := by decide +kernel
theorem span47_clear : span47.part (siluAt true span47.n span47.n) 0 span47.count = true :=
  Span.join span47_clear_0 span47_clear_1 rfl rfl
theorem span48_clear_0 : span48.part (siluAt true span48.n span48.n) 0 9 = true := by decide +kernel
theorem span48_clear_1 : span48.part (siluAt true span48.n span48.n) 9 8 = true := by decide +kernel
theorem span48_clear : span48.part (siluAt true span48.n span48.n) 0 span48.count = true :=
  Span.join span48_clear_0 span48_clear_1 rfl rfl
theorem span49_clear_0 : span49.part (siluAt true span49.n span49.n) 0 9 = true := by decide +kernel
theorem span49_clear_1 : span49.part (siluAt true span49.n span49.n) 9 8 = true := by decide +kernel
theorem span49_clear : span49.part (siluAt true span49.n span49.n) 0 span49.count = true :=
  Span.join span49_clear_0 span49_clear_1 rfl rfl
theorem span50_clear_0 : span50.part (siluAt true span50.n span50.n) 0 9 = true := by decide +kernel
theorem span50_clear_1 : span50.part (siluAt true span50.n span50.n) 9 8 = true := by decide +kernel
theorem span50_clear : span50.part (siluAt true span50.n span50.n) 0 span50.count = true :=
  Span.join span50_clear_0 span50_clear_1 rfl rfl
theorem span51_clear : span51.part (siluAt false span51.n span51.n) 0 span51.count = true := by decide +kernel

end AsIf.Silu
