import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 10. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span56_clear_0 : span56.part (siluAt false span56.n span56.n) 0 256 = true := by decide +kernel
theorem span56_clear_1 : span56.part (siluAt false span56.n span56.n) 256 256 = true := by decide +kernel
theorem span56_clear_2 : span56.part (siluAt false span56.n span56.n) 512 256 = true := by decide +kernel
theorem span56_clear_3 : span56.part (siluAt false span56.n span56.n) 768 256 = true := by decide +kernel
theorem span56_clear_01 : span56.part (siluAt false span56.n span56.n) 0 512 = true :=
  Span.join span56_clear_0 span56_clear_1 rfl rfl
theorem span56_clear_02 : span56.part (siluAt false span56.n span56.n) 0 768 = true :=
  Span.join span56_clear_01 span56_clear_2 rfl rfl
theorem span56_clear : span56.part (siluAt false span56.n span56.n) 0 span56.count = true :=
  Span.join span56_clear_02 span56_clear_3 rfl rfl
theorem span57_clear_0 : span57.part (siluAt false span57.n span57.n) 0 4 = true := by decide +kernel
theorem span57_clear_1 : span57.part (siluAt false span57.n span57.n) 4 4 = true := by decide +kernel
theorem span57_clear_2 : span57.part (siluAt false span57.n span57.n) 8 4 = true := by decide +kernel
theorem span57_clear_3 : span57.part (siluAt false span57.n span57.n) 12 4 = true := by decide +kernel
theorem span57_clear_01 : span57.part (siluAt false span57.n span57.n) 0 8 = true :=
  Span.join span57_clear_0 span57_clear_1 rfl rfl
theorem span57_clear_02 : span57.part (siluAt false span57.n span57.n) 0 12 = true :=
  Span.join span57_clear_01 span57_clear_2 rfl rfl
theorem span57_clear : span57.part (siluAt false span57.n span57.n) 0 span57.count = true :=
  Span.join span57_clear_02 span57_clear_3 rfl rfl
theorem span58_clear_0 : span58.part (siluAt false span58.n span58.n) 0 8 = true := by decide +kernel
theorem span58_clear_1 : span58.part (siluAt false span58.n span58.n) 8 8 = true := by decide +kernel
theorem span58_clear : span58.part (siluAt false span58.n span58.n) 0 span58.count = true :=
  Span.join span58_clear_0 span58_clear_1 rfl rfl
theorem span59_clear_0 : span59.part (siluAt false span59.n span59.n) 0 8 = true := by decide +kernel
theorem span59_clear_1 : span59.part (siluAt false span59.n span59.n) 8 8 = true := by decide +kernel
theorem span59_clear : span59.part (siluAt false span59.n span59.n) 0 span59.count = true :=
  Span.join span59_clear_0 span59_clear_1 rfl rfl
theorem span60_clear_0 : span60.part (siluAt false span60.n span60.n) 0 8 = true := by decide +kernel
theorem span60_clear_1 : span60.part (siluAt false span60.n span60.n) 8 8 = true := by decide +kernel
theorem span60_clear : span60.part (siluAt false span60.n span60.n) 0 span60.count = true :=
  Span.join span60_clear_0 span60_clear_1 rfl rfl
theorem span61_clear_0 : span61.part (siluAt false span61.n span61.n) 0 8 = true := by decide +kernel
theorem span61_clear_1 : span61.part (siluAt false span61.n span61.n) 8 8 = true := by decide +kernel
theorem span61_clear : span61.part (siluAt false span61.n span61.n) 0 span61.count = true :=
  Span.join span61_clear_0 span61_clear_1 rfl rfl
theorem span62_clear_0 : span62.part (siluAt false span62.n span62.n) 0 8 = true := by decide +kernel
theorem span62_clear_1 : span62.part (siluAt false span62.n span62.n) 8 8 = true := by decide +kernel
theorem span62_clear : span62.part (siluAt false span62.n span62.n) 0 span62.count = true :=
  Span.join span62_clear_0 span62_clear_1 rfl rfl

end AsIf.Silu
