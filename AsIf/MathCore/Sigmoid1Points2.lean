import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! The inputs that the sweeps of `sigmoidf` skip, part 2: each is computed on its own. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span10_points : span10.points (sigmoidAt 1 12) hardWords ordinaryF 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points (sigmoidAt 1 12) hardWords ordinaryF 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points (sigmoidAt 1 12) hardWords ordinaryF 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points (sigmoidAt 1 12) hardWords ordinaryF 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points (sigmoidAt 1 12) hardWords ordinaryF 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points (sigmoidAt 1 12) hardWords ordinaryF 0 span15.skip.length = true := by decide +kernel

end AsIf.Sigmoid1
