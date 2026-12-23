import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep1
import AsIf.MathCore.ExpNegSqSweep2

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e7_0_points : r20e7_0.points 0 r20e7_0.skip.length = true := by decide +kernel

theorem r20e7_1_points : r20e7_1.points 0 r20e7_1.skip.length = true := by decide +kernel

theorem r20e7_2_points : r20e7_2.points 0 r20e7_2.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
