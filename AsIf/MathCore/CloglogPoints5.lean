import AsIf.MathCore.CloglogRuns

/-! The inputs that the sweeps skip, part 5: each is computed on its own. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk307_points_0 : job.settled walk307 0 40 = true := by decide +kernel
theorem walk307_points_1 : job.settled walk307 40 40 = true := by decide +kernel
theorem walk307_points_2 : job.settled walk307 80 40 = true := by decide +kernel
theorem walk307_points_3 : job.settled walk307 120 40 = true := by decide +kernel
theorem walk307_points_4 : job.settled walk307 160 40 = true := by decide +kernel
theorem walk307_points_5 : job.settled walk307 200 40 = true := by decide +kernel
theorem walk307_points_6 : job.settled walk307 240 40 = true := by decide +kernel
theorem walk307_points_7 : job.settled walk307 280 40 = true := by decide +kernel
theorem walk307_points_8 : job.settled walk307 320 40 = true := by decide +kernel
theorem walk307_points_9 : job.settled walk307 360 40 = true := by decide +kernel
theorem walk307_points_01 : job.settled walk307 0 80 = true :=
  settled_join walk307_points_0 walk307_points_1 rfl rfl
theorem walk307_points_02 : job.settled walk307 0 120 = true :=
  settled_join walk307_points_01 walk307_points_2 rfl rfl
theorem walk307_points_03 : job.settled walk307 0 160 = true :=
  settled_join walk307_points_02 walk307_points_3 rfl rfl
theorem walk307_points_04 : job.settled walk307 0 200 = true :=
  settled_join walk307_points_03 walk307_points_4 rfl rfl
theorem walk307_points_05 : job.settled walk307 0 240 = true :=
  settled_join walk307_points_04 walk307_points_5 rfl rfl
theorem walk307_points_06 : job.settled walk307 0 280 = true :=
  settled_join walk307_points_05 walk307_points_6 rfl rfl
theorem walk307_points_07 : job.settled walk307 0 320 = true :=
  settled_join walk307_points_06 walk307_points_7 rfl rfl
theorem walk307_points_08 : job.settled walk307 0 360 = true :=
  settled_join walk307_points_07 walk307_points_8 rfl rfl
theorem walk307_points : job.settled walk307 0 walk307.r.skip.length = true :=
  settled_join walk307_points_08 walk307_points_9 rfl rfl
theorem walk308_points : job.settled walk308 0 walk308.r.skip.length = true := by decide +kernel
theorem walk309_points : job.settled walk309 0 walk309.r.skip.length = true := by decide +kernel
theorem walk310_points : job.settled walk310 0 walk310.r.skip.length = true := by decide +kernel
theorem walk311_points : job.settled walk311 0 walk311.r.skip.length = true := by decide +kernel

end AsIf.Cloglog
