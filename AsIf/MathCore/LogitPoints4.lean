import AsIf.MathCore.LogitRuns

/-! The inputs that the sweeps skip, part 4: each is computed on its own. -/

namespace AsIf.Logit
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk282_points : job.settled walk282 0 walk282.r.skip.length = true := by decide +kernel
theorem walk283_points : job.settled walk283 0 walk283.r.skip.length = true := by decide +kernel
theorem walk284_points : job.settled walk284 0 walk284.r.skip.length = true := by decide +kernel
theorem walk285_points : job.settled walk285 0 walk285.r.skip.length = true := by decide +kernel
theorem walk286_points : job.settled walk286 0 walk286.r.skip.length = true := by decide +kernel
theorem walk287_points : job.settled walk287 0 walk287.r.skip.length = true := by decide +kernel
theorem walk288_points : job.settled walk288 0 walk288.r.skip.length = true := by decide +kernel
theorem walk289_points : job.settled walk289 0 walk289.r.skip.length = true := by decide +kernel
theorem walk290_points : job.settled walk290 0 walk290.r.skip.length = true := by decide +kernel
theorem walk291_points : job.settled walk291 0 walk291.r.skip.length = true := by decide +kernel
theorem walk292_points : job.settled walk292 0 walk292.r.skip.length = true := by decide +kernel
theorem walk293_points : job.settled walk293 0 walk293.r.skip.length = true := by decide +kernel
theorem walk294_points : job.settled walk294 0 walk294.r.skip.length = true := by decide +kernel
theorem walk295_points : job.settled walk295 0 walk295.r.skip.length = true := by decide +kernel
theorem walk296_points : job.settled walk296 0 walk296.r.skip.length = true := by decide +kernel
theorem walk297_points : job.settled walk297 0 walk297.r.skip.length = true := by decide +kernel
theorem walk298_points : job.settled walk298 0 walk298.r.skip.length = true := by decide +kernel
theorem walk299_points : job.settled walk299 0 walk299.r.skip.length = true := by decide +kernel
theorem walk300_points : job.settled walk300 0 walk300.r.skip.length = true := by decide +kernel
theorem walk301_points : job.settled walk301 0 walk301.r.skip.length = true := by decide +kernel
theorem walk302_points : job.settled walk302 0 walk302.r.skip.length = true := by decide +kernel
theorem walk303_points_0 : job.settled walk303 0 29 = true := by decide +kernel
theorem walk303_points_1 : job.settled walk303 29 28 = true := by decide +kernel
theorem walk303_points : job.settled walk303 0 walk303.r.skip.length = true :=
  settled_join walk303_points_0 walk303_points_1 rfl rfl
theorem direct0_points : direct0.r.points (oddsOne direct0.c) hardWords magF 0 direct0.r.skip.length = true := by decide +kernel
theorem direct1_points : direct1.r.points (oddsOne direct1.c) hardWords magF 0 direct1.r.skip.length = true := by decide +kernel
theorem direct2_points : direct2.r.points (oddsOne direct2.c) hardWords magF 0 direct2.r.skip.length = true := by decide +kernel
theorem direct3_points : direct3.r.points (oddsOne direct3.c) hardWords magF 0 direct3.r.skip.length = true := by decide +kernel
theorem direct4_points : direct4.r.points (oddsOne direct4.c) hardWords magF 0 direct4.r.skip.length = true := by decide +kernel
theorem direct5_points : direct5.r.points (oddsOne direct5.c) hardWords magF 0 direct5.r.skip.length = true := by decide +kernel
theorem direct6_points : direct6.r.points (oddsOne direct6.c) hardWords magF 0 direct6.r.skip.length = true := by decide +kernel
theorem direct7_points : direct7.r.points (oddsOne direct7.c) hardWords magF 0 direct7.r.skip.length = true := by decide +kernel
theorem direct8_points : direct8.r.points (oddsOne direct8.c) hardWords magF 0 direct8.r.skip.length = true := by decide +kernel
theorem direct9_points : direct9.r.points (oddsOne direct9.c) hardWords magF 0 direct9.r.skip.length = true := by decide +kernel
theorem direct10_points : direct10.r.points (oddsOne direct10.c) hardWords magF 0 direct10.r.skip.length = true := by decide +kernel
theorem direct11_points : direct11.r.points (oddsOne direct11.c) hardWords magF 0 direct11.r.skip.length = true := by decide +kernel
theorem direct12_points : direct12.r.points (oddsOne direct12.c) hardWords magF 0 direct12.r.skip.length = true := by decide +kernel
theorem direct13_points : direct13.r.points (oddsOne direct13.c) hardWords magF 0 direct13.r.skip.length = true := by decide +kernel
theorem direct14_points : direct14.r.points (oddsOne direct14.c) hardWords magF 0 direct14.r.skip.length = true := by decide +kernel

end AsIf.Logit
