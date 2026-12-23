import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep20
import AsIf.MathCore.ExpNegSqSweep21

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r23e2_1_points : r23e2_1.points 0 r23e2_1.skip.length = true := by decide +kernel

theorem r23e2_2_points : r23e2_2.points 0 r23e2_2.skip.length = true := by decide +kernel

theorem r23e2_3_points : r23e2_3.points 0 r23e2_3.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
