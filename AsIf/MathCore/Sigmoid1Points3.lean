import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! The inputs that the sweeps of `sigmoidf` skip, part 3: each is computed on its own. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span16_points : span16.points (sigmoidAt 1 12) hardWords ordinaryF 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points (sigmoidAt 1 12) hardWords ordinaryF 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points (sigmoidAt 1 12) hardWords smallF 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points (sigmoidAt 1 12) hardWords smallF 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points (sigmoidAt 1 12) hardWords smallF 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points (sigmoidAt 1 12) hardWords smallF 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points (sigmoidAt 1 12) hardWords smallF 0 span22.skip.length = true := by decide +kernel
theorem span23_points : span23.points (sigmoidAt 1 12) hardWords smallF 0 span23.skip.length = true := by decide +kernel
theorem span24_points : span24.points (sigmoidAt 1 12) hardWords smallF 0 span24.skip.length = true := by decide +kernel
theorem span25_points : span25.points (sigmoidAt 1 12) hardWords ordinaryF 0 span25.skip.length = true := by decide +kernel
theorem span26_points : span26.points (sigmoidAt 1 12) hardWords ordinaryF 0 span26.skip.length = true := by decide +kernel
theorem span27_points : span27.points (sigmoidAt 1 12) hardWords ordinaryF 0 span27.skip.length = true := by decide +kernel
theorem span28_points : span28.points (sigmoidAt 1 12) hardWords ordinaryF 0 span28.skip.length = true := by decide +kernel
theorem span29_points : span29.points (sigmoidAt 1 12) hardWords ordinaryF 0 span29.skip.length = true := by decide +kernel
theorem span30_points : span30.points (sigmoidAt 1 12) hardWords ordinaryF 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points (sigmoidAt 1 12) hardWords ordinaryF 0 span31.skip.length = true := by decide +kernel
theorem span32_points : span32.points (sigmoidAt 1 12) hardWords ordinaryF 0 span32.skip.length = true := by decide +kernel
theorem span33_points : span33.points (sigmoidAt 1 12) hardWords ordinaryF 0 span33.skip.length = true := by decide +kernel
theorem span34_points : span34.points (sigmoidAt 1 12) hardWords smallF 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points (sigmoidAt 1 12) hardWords smallF 0 span35.skip.length = true := by decide +kernel
theorem span36_points : span36.points (sigmoidAt 1 12) hardWords smallF 0 span36.skip.length = true := by decide +kernel
theorem span37_points : span37.points (sigmoidAt 1 12) hardWords smallF 0 span37.skip.length = true := by decide +kernel
theorem span38_points : span38.points (sigmoidAt 1 12) hardWords smallF 0 span38.skip.length = true := by decide +kernel
theorem span39_points : span39.points (sigmoidAt 1 12) hardWords smallF 0 span39.skip.length = true := by decide +kernel
theorem span40_points : span40.points (sigmoidAt 1 12) hardWords smallF 0 span40.skip.length = true := by decide +kernel

end AsIf.Sigmoid1
