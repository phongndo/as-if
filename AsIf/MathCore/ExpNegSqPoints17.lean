import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep25
import AsIf.MathCore.ExpNegSqSweep26

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r25e0_2_points : r25e0_2.points 0 r25e0_2.skip.length = true := by decide +kernel

theorem r26e0_0_points : r26e0_0.points 0 r26e0_0.skip.length = true := by decide +kernel

theorem r26e0_1_points : r26e0_1.points 0 r26e0_1.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
