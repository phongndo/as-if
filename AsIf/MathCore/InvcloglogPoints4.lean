import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! The inputs that the sweeps of `invcloglogf` skip, part 4: each is computed on its own. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span63_points : span63.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span63.skip.length = true := by decide +kernel
theorem span64_points : span64.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span64.skip.length = true := by decide +kernel
theorem span65_points : span65.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span65.skip.length = true := by decide +kernel
theorem span66_points : span66.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span66.skip.length = true := by decide +kernel
theorem span67_points : span67.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span67.skip.length = true := by decide +kernel
theorem span68_points : span68.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span68.skip.length = true := by decide +kernel
theorem span69_points : span69.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span69.skip.length = true := by decide +kernel
theorem span70_points : span70.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span70.skip.length = true := by decide +kernel
theorem span71_points : span71.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span71.skip.length = true := by decide +kernel
theorem span72_points : span72.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span72.skip.length = true := by decide +kernel
theorem span73_points : span73.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span73.skip.length = true := by decide +kernel
theorem span74_points : span74.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span74.skip.length = true := by decide +kernel
theorem span75_points : span75.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span75.skip.length = true := by decide +kernel
theorem span76_points : span76.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span76.skip.length = true := by decide +kernel
theorem span77_points : span77.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span77.skip.length = true := by decide +kernel
theorem span78_points : span78.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span78.skip.length = true := by decide +kernel
theorem span79_points : span79.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span79.skip.length = true := by decide +kernel
theorem span80_points : span80.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span80.skip.length = true := by decide +kernel
theorem span81_points : span81.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span81.skip.length = true := by decide +kernel
theorem span82_points : span82.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span82.skip.length = true := by decide +kernel
theorem span83_points : span83.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span83.skip.length = true := by decide +kernel
theorem span84_points : span84.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span84.skip.length = true := by decide +kernel
theorem span85_points : span85.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span85.skip.length = true := by decide +kernel
theorem span86_points_0 : span86.points (cloglogAt 1 12 14) hardWords ordinaryF 0 29 = true := by decide +kernel
theorem span86_points_1 : span86.points (cloglogAt 1 12 14) hardWords ordinaryF 29 29 = true := by decide +kernel
theorem span86_points : span86.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span86.skip.length = true :=
  pointRange_join span86_points_0 span86_points_1 rfl rfl
theorem span87_points_0 : span87.points (cloglogAt 1 12 14) hardWords ordinaryF 0 22 = true := by decide +kernel
theorem span87_points_1 : span87.points (cloglogAt 1 12 14) hardWords ordinaryF 22 21 = true := by decide +kernel
theorem span87_points : span87.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span87.skip.length = true :=
  pointRange_join span87_points_0 span87_points_1 rfl rfl
theorem span88_points : span88.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span88.skip.length = true := by decide +kernel

end AsIf.Invcloglog
