import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 14. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span114_clear_0 : span114.part (mishAt false span114.n span114.n) 0 256 = true := by decide +kernel
theorem span114_clear_1 : span114.part (mishAt false span114.n span114.n) 256 256 = true := by decide +kernel
theorem span114_clear_2 : span114.part (mishAt false span114.n span114.n) 512 256 = true := by decide +kernel
theorem span114_clear_3 : span114.part (mishAt false span114.n span114.n) 768 256 = true := by decide +kernel
theorem span114_clear_01 : span114.part (mishAt false span114.n span114.n) 0 512 = true :=
  Span.join span114_clear_0 span114_clear_1 rfl rfl
theorem span114_clear_02 : span114.part (mishAt false span114.n span114.n) 0 768 = true :=
  Span.join span114_clear_01 span114_clear_2 rfl rfl
theorem span114_clear : span114.part (mishAt false span114.n span114.n) 0 span114.count = true :=
  Span.join span114_clear_02 span114_clear_3 rfl rfl

end AsIf.Mish
