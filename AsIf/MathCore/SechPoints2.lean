import AsIf.MathCore.SechRuns
import AsIf.MathCore.SechMain

/-! The inputs that the sweeps of `sechf` skip, part 2: each is computed on its own. -/

namespace AsIf.Sech

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span13_points : span13.points hardWords outcomeF 0 span13.skip.length = true := by decide +kernel
theorem span14_points_0 : span14.points hardWords outcomeF 0 27 = true := by decide +kernel
theorem span14_points_1 : span14.points hardWords outcomeF 27 28 = true := by decide +kernel
theorem span14_points : span14.points hardWords outcomeF 0 span14.skip.length = true :=
  pointRange_join span14_points_0 span14_points_1 rfl rfl
theorem span15_points : span15.points hardWords outcomeF 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points hardWords outcomeF 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points hardWords outcomeF 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points hardWords outcomeF 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points hardWords outcomeF 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points hardWords outcomeF 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points hardWords outcomeF 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points hardWords outcomeF 0 span22.skip.length = true := by decide +kernel
theorem span23_points : span23.points hardWords outcomeF 0 span23.skip.length = true := by decide +kernel
theorem span24_points : span24.points hardWords outcomeF 0 span24.skip.length = true := by decide +kernel
theorem span25_points : span25.points hardWords outcomeF 0 span25.skip.length = true := by decide +kernel
theorem span26_points : span26.points hardWords outcomeF 0 span26.skip.length = true := by decide +kernel
theorem span27_points : span27.points hardWords outcomeF 0 span27.skip.length = true := by decide +kernel
theorem span28_points : span28.points hardWords outcomeF 0 span28.skip.length = true := by decide +kernel
theorem span29_points : span29.points hardWords outcomeF 0 span29.skip.length = true := by decide +kernel
theorem span30_points : span30.points hardWords outcomeF 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points hardWords outcomeF 0 span31.skip.length = true := by decide +kernel
theorem span32_points : span32.points hardWords outcomeF 0 span32.skip.length = true := by decide +kernel
theorem span33_points : span33.points hardWords outcomeF 0 span33.skip.length = true := by decide +kernel
theorem span34_points : span34.points hardWords outcomeF 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points hardWords outcomeF 0 span35.skip.length = true := by decide +kernel
theorem span36_points : span36.points hardWords outcomeF 0 span36.skip.length = true := by decide +kernel
theorem span37_points : span37.points hardWords outcomeF 0 span37.skip.length = true := by decide +kernel
theorem span38_points : span38.points hardWords outcomeF 0 span38.skip.length = true := by decide +kernel
theorem span39_points_0 : span39.points hardWords outcomeF 0 39 = true := by decide +kernel
theorem span39_points_1 : span39.points hardWords outcomeF 39 39 = true := by decide +kernel
theorem span39_points_2 : span39.points hardWords outcomeF 78 39 = true := by decide +kernel
theorem span39_points_3 : span39.points hardWords outcomeF 117 40 = true := by decide +kernel
theorem span39_points_01 : span39.points hardWords outcomeF 0 78 = true :=
  pointRange_join span39_points_0 span39_points_1 rfl rfl
theorem span39_points_02 : span39.points hardWords outcomeF 0 117 = true :=
  pointRange_join span39_points_01 span39_points_2 rfl rfl
theorem span39_points : span39.points hardWords outcomeF 0 span39.skip.length = true :=
  pointRange_join span39_points_02 span39_points_3 rfl rfl

end AsIf.Sech
