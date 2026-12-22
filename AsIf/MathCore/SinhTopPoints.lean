import AsIf.MathCore.SinhTop

/-! The sweep of the last run, and the points that the runs of `e^x` skip from 18 on. -/

namespace AsIf.Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem topRun_clear : topRun.part 0 topRun.count = true := by decide +kernel

theorem top4_points_0 : topRange Exp.p4 (18*2^19) 0 63 = true := by decide +kernel
theorem top4_points_1 : topRange Exp.p4 (18*2^19) 63 42 = true := by decide +kernel
theorem top4_points_2 : topRange Exp.p4 (18*2^19) 105 43 = true := by decide +kernel
theorem top4_points_01 : topRange Exp.p4 (18*2^19) 0 105 = true :=
  topRange_join top4_points_0 top4_points_1 rfl rfl
theorem top4_points : topRange Exp.p4 (18*2^19) 0 Exp.p4.skip.length = true :=
  topRange_join top4_points_01 top4_points_2 rfl rfl

theorem top5_points_0 : topRange Exp.p5 0 0 54 = true := by decide +kernel
theorem top5_points_1 : topRange Exp.p5 0 54 54 = true := by decide +kernel
theorem top5_points_2 : topRange Exp.p5 0 108 55 = true := by decide +kernel
theorem top5_points_3 : topRange Exp.p5 0 163 54 = true := by decide +kernel
theorem top5_points_4 : topRange Exp.p5 0 217 55 = true := by decide +kernel
theorem top5_points_01 : topRange Exp.p5 0 0 108 = true :=
  topRange_join top5_points_0 top5_points_1 rfl rfl
theorem top5_points_02 : topRange Exp.p5 0 0 163 = true :=
  topRange_join top5_points_01 top5_points_2 rfl rfl
theorem top5_points_03 : topRange Exp.p5 0 0 217 = true :=
  topRange_join top5_points_02 top5_points_3 rfl rfl
theorem top5_points : topRange Exp.p5 0 0 Exp.p5.skip.length = true :=
  topRange_join top5_points_03 top5_points_4 rfl rfl

theorem top6_points_0 : topRange Exp.p6 0 0 54 = true := by decide +kernel
theorem top6_points_1 : topRange Exp.p6 0 54 55 = true := by decide +kernel
theorem top6_points_2 : topRange Exp.p6 0 109 54 = true := by decide +kernel
theorem top6_points_3 : topRange Exp.p6 0 163 55 = true := by decide +kernel
theorem top6_points_01 : topRange Exp.p6 0 0 109 = true :=
  topRange_join top6_points_0 top6_points_1 rfl rfl
theorem top6_points_02 : topRange Exp.p6 0 0 163 = true :=
  topRange_join top6_points_01 top6_points_2 rfl rfl
theorem top6_points : topRange Exp.p6 0 0 Exp.p6.skip.length = true :=
  topRange_join top6_points_02 top6_points_3 rfl rfl

theorem topRun_points : topRange topRun 0 0 topRun.skip.length = true := by decide +kernel

end AsIf.Hyp
