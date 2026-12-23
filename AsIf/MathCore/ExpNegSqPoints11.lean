import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep16
import AsIf.MathCore.ExpNegSqSweep17

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e4_1_points : r22e4_1.points 0 r22e4_1.skip.length = true := by decide +kernel

theorem r22e4_2_points : r22e4_2.points 0 r22e4_2.skip.length = true := by decide +kernel

theorem r22e4_3_points : r22e4_3.points 0 r22e4_3.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
