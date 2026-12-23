import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 12. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span51_clear_0 : span51.part (softplusAt span51.n 6 8) 0 256 = true := by decide +kernel
theorem span51_clear_1 : span51.part (softplusAt span51.n 6 8) 256 256 = true := by decide +kernel
theorem span51_clear_2 : span51.part (softplusAt span51.n 6 8) 512 256 = true := by decide +kernel
theorem span51_clear_3 : span51.part (softplusAt span51.n 6 8) 768 256 = true := by decide +kernel
theorem span51_clear_01 : span51.part (softplusAt span51.n 6 8) 0 512 = true :=
  Span.join span51_clear_0 span51_clear_1 rfl rfl
theorem span51_clear_02 : span51.part (softplusAt span51.n 6 8) 0 768 = true :=
  Span.join span51_clear_01 span51_clear_2 rfl rfl
theorem span51_clear : span51.part (softplusAt span51.n 6 8) 0 span51.count = true :=
  Span.join span51_clear_02 span51_clear_3 rfl rfl
theorem span52_clear_0 : span52.part (softplusAt span52.n 6 8) 0 16 = true := by decide +kernel
theorem span52_clear_1 : span52.part (softplusAt span52.n 6 8) 16 16 = true := by decide +kernel
theorem span52_clear_2 : span52.part (softplusAt span52.n 6 8) 32 16 = true := by decide +kernel
theorem span52_clear_3 : span52.part (softplusAt span52.n 6 8) 48 16 = true := by decide +kernel
theorem span52_clear_01 : span52.part (softplusAt span52.n 6 8) 0 32 = true :=
  Span.join span52_clear_0 span52_clear_1 rfl rfl
theorem span52_clear_02 : span52.part (softplusAt span52.n 6 8) 0 48 = true :=
  Span.join span52_clear_01 span52_clear_2 rfl rfl
theorem span52_clear : span52.part (softplusAt span52.n 6 8) 0 span52.count = true :=
  Span.join span52_clear_02 span52_clear_3 rfl rfl
theorem span53_clear_0 : span53.part (softplusAt span53.n 6 8) 0 16 = true := by decide +kernel
theorem span53_clear_1 : span53.part (softplusAt span53.n 6 8) 16 16 = true := by decide +kernel
theorem span53_clear : span53.part (softplusAt span53.n 6 8) 0 span53.count = true :=
  Span.join span53_clear_0 span53_clear_1 rfl rfl

end AsIf.Softplus
