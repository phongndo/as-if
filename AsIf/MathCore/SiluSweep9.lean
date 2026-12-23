import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 9. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span54_clear_0 : span54.part (siluAt false span54.n span54.n) 0 256 = true := by decide +kernel
theorem span54_clear_1 : span54.part (siluAt false span54.n span54.n) 256 256 = true := by decide +kernel
theorem span54_clear_2 : span54.part (siluAt false span54.n span54.n) 512 256 = true := by decide +kernel
theorem span54_clear_3 : span54.part (siluAt false span54.n span54.n) 768 256 = true := by decide +kernel
theorem span54_clear_01 : span54.part (siluAt false span54.n span54.n) 0 512 = true :=
  Span.join span54_clear_0 span54_clear_1 rfl rfl
theorem span54_clear_02 : span54.part (siluAt false span54.n span54.n) 0 768 = true :=
  Span.join span54_clear_01 span54_clear_2 rfl rfl
theorem span54_clear : span54.part (siluAt false span54.n span54.n) 0 span54.count = true :=
  Span.join span54_clear_02 span54_clear_3 rfl rfl
theorem span55_clear_0 : span55.part (siluAt false span55.n span55.n) 0 256 = true := by decide +kernel
theorem span55_clear_1 : span55.part (siluAt false span55.n span55.n) 256 256 = true := by decide +kernel
theorem span55_clear_2 : span55.part (siluAt false span55.n span55.n) 512 256 = true := by decide +kernel
theorem span55_clear_3 : span55.part (siluAt false span55.n span55.n) 768 256 = true := by decide +kernel
theorem span55_clear_01 : span55.part (siluAt false span55.n span55.n) 0 512 = true :=
  Span.join span55_clear_0 span55_clear_1 rfl rfl
theorem span55_clear_02 : span55.part (siluAt false span55.n span55.n) 0 768 = true :=
  Span.join span55_clear_01 span55_clear_2 rfl rfl
theorem span55_clear : span55.part (siluAt false span55.n span55.n) 0 span55.count = true :=
  Span.join span55_clear_02 span55_clear_3 rfl rfl

end AsIf.Silu
