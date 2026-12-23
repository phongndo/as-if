import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 8. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span52_clear_0 : span52.part (siluAt false span52.n span52.n) 0 256 = true := by decide +kernel
theorem span52_clear_1 : span52.part (siluAt false span52.n span52.n) 256 256 = true := by decide +kernel
theorem span52_clear_2 : span52.part (siluAt false span52.n span52.n) 512 256 = true := by decide +kernel
theorem span52_clear_3 : span52.part (siluAt false span52.n span52.n) 768 256 = true := by decide +kernel
theorem span52_clear_01 : span52.part (siluAt false span52.n span52.n) 0 512 = true :=
  Span.join span52_clear_0 span52_clear_1 rfl rfl
theorem span52_clear_02 : span52.part (siluAt false span52.n span52.n) 0 768 = true :=
  Span.join span52_clear_01 span52_clear_2 rfl rfl
theorem span52_clear : span52.part (siluAt false span52.n span52.n) 0 span52.count = true :=
  Span.join span52_clear_02 span52_clear_3 rfl rfl
theorem span53_clear_0 : span53.part (siluAt false span53.n span53.n) 0 256 = true := by decide +kernel
theorem span53_clear_1 : span53.part (siluAt false span53.n span53.n) 256 256 = true := by decide +kernel
theorem span53_clear_2 : span53.part (siluAt false span53.n span53.n) 512 256 = true := by decide +kernel
theorem span53_clear_3 : span53.part (siluAt false span53.n span53.n) 768 256 = true := by decide +kernel
theorem span53_clear_01 : span53.part (siluAt false span53.n span53.n) 0 512 = true :=
  Span.join span53_clear_0 span53_clear_1 rfl rfl
theorem span53_clear_02 : span53.part (siluAt false span53.n span53.n) 0 768 = true :=
  Span.join span53_clear_01 span53_clear_2 rfl rfl
theorem span53_clear : span53.part (siluAt false span53.n span53.n) 0 span53.count = true :=
  Span.join span53_clear_02 span53_clear_3 rfl rfl

end AsIf.Silu
