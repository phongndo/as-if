import AsIf.MathCore.CloglogRuns

/-! The inputs that the sweeps skip, part 6: each is computed on its own. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk312_points : job.settled walk312 0 walk312.r.skip.length = true := by decide +kernel
theorem walk313_points : job.settled walk313 0 walk313.r.skip.length = true := by decide +kernel
theorem walk314_points : job.settled walk314 0 walk314.r.skip.length = true := by decide +kernel
theorem walk315_points_0 : job.settled walk315 0 35 = true := by decide +kernel
theorem walk315_points_1 : job.settled walk315 35 35 = true := by decide +kernel
theorem walk315_points_2 : job.settled walk315 70 35 = true := by decide +kernel
theorem walk315_points_3 : job.settled walk315 105 35 = true := by decide +kernel
theorem walk315_points_4 : job.settled walk315 140 35 = true := by decide +kernel
theorem walk315_points_5 : job.settled walk315 175 33 = true := by decide +kernel
theorem walk315_points_01 : job.settled walk315 0 70 = true :=
  settled_join walk315_points_0 walk315_points_1 rfl rfl
theorem walk315_points_02 : job.settled walk315 0 105 = true :=
  settled_join walk315_points_01 walk315_points_2 rfl rfl
theorem walk315_points_03 : job.settled walk315 0 140 = true :=
  settled_join walk315_points_02 walk315_points_3 rfl rfl
theorem walk315_points_04 : job.settled walk315 0 175 = true :=
  settled_join walk315_points_03 walk315_points_4 rfl rfl
theorem walk315_points : job.settled walk315 0 walk315.r.skip.length = true :=
  settled_join walk315_points_04 walk315_points_5 rfl rfl
theorem walk316_points : job.settled walk316 0 walk316.r.skip.length = true := by decide +kernel
theorem walk317_points : job.settled walk317 0 walk317.r.skip.length = true := by decide +kernel
theorem walk318_points : job.settled walk318 0 walk318.r.skip.length = true := by decide +kernel
theorem walk319_points_0 : job.settled walk319 0 31 = true := by decide +kernel
theorem walk319_points_1 : job.settled walk319 31 31 = true := by decide +kernel
theorem walk319_points_2 : job.settled walk319 62 31 = true := by decide +kernel
theorem walk319_points_3 : job.settled walk319 93 28 = true := by decide +kernel
theorem walk319_points_01 : job.settled walk319 0 62 = true :=
  settled_join walk319_points_0 walk319_points_1 rfl rfl
theorem walk319_points_02 : job.settled walk319 0 93 = true :=
  settled_join walk319_points_01 walk319_points_2 rfl rfl
theorem walk319_points : job.settled walk319 0 walk319.r.skip.length = true :=
  settled_join walk319_points_02 walk319_points_3 rfl rfl

end AsIf.Cloglog
