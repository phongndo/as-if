import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep4
import AsIf.MathCore.ExpNegSqSweep5

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e7_6_points : r20e7_6.points 0 r20e7_6.skip.length = true := by decide +kernel

theorem r20e7_7_points : r20e7_7.points 0 r20e7_7.skip.length = true := by decide +kernel

theorem r21e5_0_points : r21e5_0.points 0 r21e5_0.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
