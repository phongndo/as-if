import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep28
import AsIf.MathCore.ExpNegSqSweep29

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r28e0_1_points : r28e0_1.points 0 r28e0_1.skip.length = true := by decide +kernel

theorem r29e0_0_points : r29e0_0.points 0 r29e0_0.skip.length = true := by decide +kernel

theorem r29e0_1_points : r29e0_1.points 0 r29e0_1.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
