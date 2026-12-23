import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep29
import AsIf.MathCore.ExpNegSqSweep30

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r30e0_0_points : r30e0_0.points 0 r30e0_0.skip.length = true := by decide +kernel

theorem r30e0_1_points : r30e0_1.points 0 r30e0_1.skip.length = true := by decide +kernel

theorem r31e0_0_points : r31e0_0.points 0 r31e0_0.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
