import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep17
import AsIf.MathCore.ExpNegSqSweep18

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e4_4_points : r22e4_4.points 0 r22e4_4.skip.length = true := by decide +kernel

theorem r22e4_5_points : r22e4_5.points 0 r22e4_5.skip.length = true := by decide +kernel

theorem r22e4_6_points : r22e4_6.points 0 r22e4_6.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
