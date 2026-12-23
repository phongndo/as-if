import AsIf.MathCore.SoftplusPoint
import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! The inputs that the sweeps of `softplusf` skip, part 3: each is computed on its own. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span56_points : span56.points softplusOne hardWords ordinaryF 0 span56.skip.length = true := by decide +kernel
theorem span57_points : span57.points softplusOne hardWords ordinaryF 0 span57.skip.length = true := by decide +kernel
theorem span58_points : span58.points softplusOne hardWords ordinaryF 0 span58.skip.length = true := by decide +kernel
theorem span59_points : span59.points softplusOne hardWords ordinaryF 0 span59.skip.length = true := by decide +kernel
theorem span60_points : span60.points softplusOne hardWords ordinaryF 0 span60.skip.length = true := by decide +kernel
theorem span61_points_0 : span61.points softplusOne hardWords ordinaryF 0 21 = true := by decide +kernel
theorem span61_points_1 : span61.points softplusOne hardWords ordinaryF 21 21 = true := by decide +kernel
theorem span61_points : span61.points softplusOne hardWords ordinaryF 0 span61.skip.length = true :=
  pointRange_join span61_points_0 span61_points_1 rfl rfl
theorem span62_points : span62.points softplusOne hardWords ordinaryF 0 span62.skip.length = true := by decide +kernel
theorem span63_points : span63.points softplusOne hardWords ordinaryF 0 span63.skip.length = true := by decide +kernel
theorem span64_points : span64.points softplusOne hardWords ordinaryF 0 span64.skip.length = true := by decide +kernel
theorem span65_points : span65.points softplusOne hardWords ordinaryF 0 span65.skip.length = true := by decide +kernel
theorem span66_points : span66.points softplusOne hardWords ordinaryF 0 span66.skip.length = true := by decide +kernel
theorem span67_points : span67.points softplusOne hardWords ordinaryF 0 span67.skip.length = true := by decide +kernel
theorem span68_points : span68.points softplusOne hardWords ordinaryF 0 span68.skip.length = true := by decide +kernel
theorem span69_points : span69.points softplusOne hardWords ordinaryF 0 span69.skip.length = true := by decide +kernel
theorem span70_points : span70.points softplusOne hardWords ordinaryF 0 span70.skip.length = true := by decide +kernel
theorem span71_points : span71.points softplusOne hardWords ordinaryF 0 span71.skip.length = true := by decide +kernel
theorem span72_points : span72.points softplusOne hardWords ordinaryF 0 span72.skip.length = true := by decide +kernel
theorem span73_points : span73.points softplusOne hardWords ordinaryF 0 span73.skip.length = true := by decide +kernel
theorem span74_points_0 : span74.points softplusOne hardWords ordinaryF 0 28 = true := by decide +kernel
theorem span74_points_1 : span74.points softplusOne hardWords ordinaryF 28 28 = true := by decide +kernel
theorem span74_points : span74.points softplusOne hardWords ordinaryF 0 span74.skip.length = true :=
  pointRange_join span74_points_0 span74_points_1 rfl rfl
theorem span75_points_0 : span75.points softplusOne hardWords ordinaryF 0 28 = true := by decide +kernel
theorem span75_points_1 : span75.points softplusOne hardWords ordinaryF 28 28 = true := by decide +kernel
theorem span75_points : span75.points softplusOne hardWords ordinaryF 0 span75.skip.length = true :=
  pointRange_join span75_points_0 span75_points_1 rfl rfl
theorem span76_points : span76.points softplusOne hardWords ordinaryF 0 span76.skip.length = true := by decide +kernel
theorem span77_points_0 : span77.points softplusOne hardWords ordinaryF 0 29 = true := by decide +kernel
theorem span77_points_1 : span77.points softplusOne hardWords ordinaryF 29 29 = true := by decide +kernel
theorem span77_points : span77.points softplusOne hardWords ordinaryF 0 span77.skip.length = true :=
  pointRange_join span77_points_0 span77_points_1 rfl rfl
theorem span78_points_0 : span78.points softplusOne hardWords ordinaryF 0 27 = true := by decide +kernel
theorem span78_points_1 : span78.points softplusOne hardWords ordinaryF 27 27 = true := by decide +kernel
theorem span78_points : span78.points softplusOne hardWords ordinaryF 0 span78.skip.length = true :=
  pointRange_join span78_points_0 span78_points_1 rfl rfl
theorem span79_points : span79.points softplusOne hardWords ordinaryF 0 span79.skip.length = true := by decide +kernel
theorem span80_points : span80.points softplusOne hardWords ordinaryF 0 span80.skip.length = true := by decide +kernel
theorem span81_points : span81.points softplusOne hardWords ordinaryF 0 span81.skip.length = true := by decide +kernel
theorem span82_points : span82.points softplusOne hardWords ordinaryF 0 span82.skip.length = true := by decide +kernel

end AsIf.Softplus
