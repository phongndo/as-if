import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep14
import AsIf.MathCore.ExpNegSqSweep15

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e3_3_points : r22e3_3.points 0 r22e3_3.skip.length = true := by decide +kernel

theorem r22e3_4_points : r22e3_4.points 0 r22e3_4.skip.length = true := by decide +kernel

theorem r22e4_0_points : r22e4_0.points 0 r22e4_0.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
