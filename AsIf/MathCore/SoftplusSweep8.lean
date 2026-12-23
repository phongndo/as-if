import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 8. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span65_clear_0 : span65.part (softplusAt span65.n 6 8) 0 8 = true := by decide +kernel
theorem span65_clear_1 : span65.part (softplusAt span65.n 6 8) 8 8 = true := by decide +kernel
theorem span65_clear : span65.part (softplusAt span65.n 6 8) 0 span65.count = true :=
  Span.join span65_clear_0 span65_clear_1 rfl rfl
theorem span66_clear_0 : span66.part (softplusAt span66.n 6 8) 0 8 = true := by decide +kernel
theorem span66_clear_1 : span66.part (softplusAt span66.n 6 8) 8 8 = true := by decide +kernel
theorem span66_clear : span66.part (softplusAt span66.n 6 8) 0 span66.count = true :=
  Span.join span66_clear_0 span66_clear_1 rfl rfl
theorem span67_clear_0 : span67.part (softplusAt span67.n 6 8) 0 8 = true := by decide +kernel
theorem span67_clear_1 : span67.part (softplusAt span67.n 6 8) 8 8 = true := by decide +kernel
theorem span67_clear : span67.part (softplusAt span67.n 6 8) 0 span67.count = true :=
  Span.join span67_clear_0 span67_clear_1 rfl rfl
theorem span68_clear_0 : span68.part (softplusAt span68.n 6 8) 0 8 = true := by decide +kernel
theorem span68_clear_1 : span68.part (softplusAt span68.n 6 8) 8 8 = true := by decide +kernel
theorem span68_clear : span68.part (softplusAt span68.n 6 8) 0 span68.count = true :=
  Span.join span68_clear_0 span68_clear_1 rfl rfl
theorem span69_clear_0 : span69.part (softplusAt span69.n 6 8) 0 8 = true := by decide +kernel
theorem span69_clear_1 : span69.part (softplusAt span69.n 6 8) 8 8 = true := by decide +kernel
theorem span69_clear : span69.part (softplusAt span69.n 6 8) 0 span69.count = true :=
  Span.join span69_clear_0 span69_clear_1 rfl rfl
theorem span70_clear_0 : span70.part (softplusAt span70.n 6 8) 0 8 = true := by decide +kernel
theorem span70_clear_1 : span70.part (softplusAt span70.n 6 8) 8 8 = true := by decide +kernel
theorem span70_clear : span70.part (softplusAt span70.n 6 8) 0 span70.count = true :=
  Span.join span70_clear_0 span70_clear_1 rfl rfl
theorem span71_clear_0 : span71.part (softplusAt span71.n 6 8) 0 8 = true := by decide +kernel
theorem span71_clear_1 : span71.part (softplusAt span71.n 6 8) 8 8 = true := by decide +kernel
theorem span71_clear : span71.part (softplusAt span71.n 6 8) 0 span71.count = true :=
  Span.join span71_clear_0 span71_clear_1 rfl rfl
theorem span72_clear_0 : span72.part (softplusAt span72.n 6 8) 0 8 = true := by decide +kernel
theorem span72_clear_1 : span72.part (softplusAt span72.n 6 8) 8 8 = true := by decide +kernel
theorem span72_clear : span72.part (softplusAt span72.n 6 8) 0 span72.count = true :=
  Span.join span72_clear_0 span72_clear_1 rfl rfl
theorem span73_clear_0 : span73.part (softplusAt span73.n 6 8) 0 8 = true := by decide +kernel
theorem span73_clear_1 : span73.part (softplusAt span73.n 6 8) 8 8 = true := by decide +kernel
theorem span73_clear : span73.part (softplusAt span73.n 6 8) 0 span73.count = true :=
  Span.join span73_clear_0 span73_clear_1 rfl rfl
theorem span74_clear_0 : span74.part (softplusAt span74.n 6 8) 0 8 = true := by decide +kernel
theorem span74_clear_1 : span74.part (softplusAt span74.n 6 8) 8 8 = true := by decide +kernel
theorem span74_clear : span74.part (softplusAt span74.n 6 8) 0 span74.count = true :=
  Span.join span74_clear_0 span74_clear_1 rfl rfl
theorem span75_clear_0 : span75.part (softplusAt span75.n 6 8) 0 8 = true := by decide +kernel
theorem span75_clear_1 : span75.part (softplusAt span75.n 6 8) 8 8 = true := by decide +kernel
theorem span75_clear : span75.part (softplusAt span75.n 6 8) 0 span75.count = true :=
  Span.join span75_clear_0 span75_clear_1 rfl rfl

end AsIf.Softplus
