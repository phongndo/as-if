import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 12. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span74_clear_0 : span74.part (siluAt false span74.n span74.n) 0 8 = true := by decide +kernel
theorem span74_clear_1 : span74.part (siluAt false span74.n span74.n) 8 8 = true := by decide +kernel
theorem span74_clear : span74.part (siluAt false span74.n span74.n) 0 span74.count = true :=
  Span.join span74_clear_0 span74_clear_1 rfl rfl
theorem span75_clear_0 : span75.part (siluAt false span75.n span75.n) 0 8 = true := by decide +kernel
theorem span75_clear_1 : span75.part (siluAt false span75.n span75.n) 8 8 = true := by decide +kernel
theorem span75_clear : span75.part (siluAt false span75.n span75.n) 0 span75.count = true :=
  Span.join span75_clear_0 span75_clear_1 rfl rfl
theorem span76_clear_0 : span76.part (siluAt false span76.n span76.n) 0 8 = true := by decide +kernel
theorem span76_clear_1 : span76.part (siluAt false span76.n span76.n) 8 8 = true := by decide +kernel
theorem span76_clear : span76.part (siluAt false span76.n span76.n) 0 span76.count = true :=
  Span.join span76_clear_0 span76_clear_1 rfl rfl
theorem span77_clear_0 : span77.part (siluAt false span77.n span77.n) 0 8 = true := by decide +kernel
theorem span77_clear_1 : span77.part (siluAt false span77.n span77.n) 8 8 = true := by decide +kernel
theorem span77_clear : span77.part (siluAt false span77.n span77.n) 0 span77.count = true :=
  Span.join span77_clear_0 span77_clear_1 rfl rfl
theorem span78_clear_0 : span78.part (siluAt false span78.n span78.n) 0 8 = true := by decide +kernel
theorem span78_clear_1 : span78.part (siluAt false span78.n span78.n) 8 8 = true := by decide +kernel
theorem span78_clear : span78.part (siluAt false span78.n span78.n) 0 span78.count = true :=
  Span.join span78_clear_0 span78_clear_1 rfl rfl
theorem span79_clear_0 : span79.part (siluAt false span79.n span79.n) 0 8 = true := by decide +kernel
theorem span79_clear_1 : span79.part (siluAt false span79.n span79.n) 8 8 = true := by decide +kernel
theorem span79_clear : span79.part (siluAt false span79.n span79.n) 0 span79.count = true :=
  Span.join span79_clear_0 span79_clear_1 rfl rfl

end AsIf.Silu
