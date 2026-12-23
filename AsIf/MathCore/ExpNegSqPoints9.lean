import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep13
import AsIf.MathCore.ExpNegSqSweep14

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e3_0_points : r22e3_0.points 0 r22e3_0.skip.length = true := by decide +kernel

theorem r22e3_1_points : r22e3_1.points 0 r22e3_1.skip.length = true := by decide +kernel

theorem r22e3_2_points : r22e3_2.points 0 r22e3_2.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
