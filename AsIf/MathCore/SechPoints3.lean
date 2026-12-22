import AsIf.MathCore.SechRuns
import AsIf.MathCore.SechMain

/-! The inputs that the sweeps of `sechf` skip, part 3: each is computed on its own. -/

namespace AsIf.Sech

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span40_points_0 : span40.points hardWords outcomeF 0 39 = true := by decide +kernel
theorem span40_points_1 : span40.points hardWords outcomeF 39 39 = true := by decide +kernel
theorem span40_points_2 : span40.points hardWords outcomeF 78 39 = true := by decide +kernel
theorem span40_points_3 : span40.points hardWords outcomeF 117 39 = true := by decide +kernel
theorem span40_points_4 : span40.points hardWords outcomeF 156 39 = true := by decide +kernel
theorem span40_points_5 : span40.points hardWords outcomeF 195 39 = true := by decide +kernel
theorem span40_points_6 : span40.points hardWords outcomeF 234 40 = true := by decide +kernel
theorem span40_points_01 : span40.points hardWords outcomeF 0 78 = true :=
  pointRange_join span40_points_0 span40_points_1 rfl rfl
theorem span40_points_02 : span40.points hardWords outcomeF 0 117 = true :=
  pointRange_join span40_points_01 span40_points_2 rfl rfl
theorem span40_points_03 : span40.points hardWords outcomeF 0 156 = true :=
  pointRange_join span40_points_02 span40_points_3 rfl rfl
theorem span40_points_04 : span40.points hardWords outcomeF 0 195 = true :=
  pointRange_join span40_points_03 span40_points_4 rfl rfl
theorem span40_points_05 : span40.points hardWords outcomeF 0 234 = true :=
  pointRange_join span40_points_04 span40_points_5 rfl rfl
theorem span40_points : span40.points hardWords outcomeF 0 span40.skip.length = true :=
  pointRange_join span40_points_05 span40_points_6 rfl rfl

end AsIf.Sech
