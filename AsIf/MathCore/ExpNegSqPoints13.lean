import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep19
import AsIf.MathCore.ExpNegSqSweep20

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r23e1_0_points : r23e1_0.points 0 r23e1_0.skip.length = true := by decide +kernel

theorem r23e1_1_points : r23e1_1.points 0 r23e1_1.skip.length = true := by decide +kernel

theorem r23e2_0_points : r23e2_0.points 0 r23e2_0.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
