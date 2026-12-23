import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep34
import AsIf.MathCore.ExpNegSqSweep35

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r34e0_1_points : r34e0_1.points 0 r34e0_1.skip.length = true := by decide +kernel

theorem r35e0_0_points : r35e0_0.points 0 r35e0_0.skip.length = true := by decide +kernel

theorem r35e0_1_points : r35e0_1.points 0 r35e0_1.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
