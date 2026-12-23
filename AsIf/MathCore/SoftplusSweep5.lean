import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 5. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span38_clear_0 : span38.part (softplusAt span38.n 6 8) 0 9 = true := by decide +kernel
theorem span38_clear_1 : span38.part (softplusAt span38.n 6 8) 9 8 = true := by decide +kernel
theorem span38_clear : span38.part (softplusAt span38.n 6 8) 0 span38.count = true :=
  Span.join span38_clear_0 span38_clear_1 rfl rfl
theorem span39_clear_0 : span39.part (softplusAt span39.n 6 8) 0 9 = true := by decide +kernel
theorem span39_clear_1 : span39.part (softplusAt span39.n 6 8) 9 8 = true := by decide +kernel
theorem span39_clear : span39.part (softplusAt span39.n 6 8) 0 span39.count = true :=
  Span.join span39_clear_0 span39_clear_1 rfl rfl
theorem span40_clear : span40.part (softplusAt span40.n 6 8) 0 span40.count = true := by decide +kernel
theorem span41_clear : span41.part (softplusAt span41.n 6 8) 0 span41.count = true := by decide +kernel
theorem span42_clear : span42.part (softplusAt span42.n 6 8) 0 span42.count = true := by decide +kernel
theorem span43_clear : span43.part (softplusAt span43.n 6 8) 0 span43.count = true := by decide +kernel

end AsIf.Softplus
