import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep26
import AsIf.MathCore.ExpNegSqSweep27

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r27e0_0_points : r27e0_0.points 0 r27e0_0.skip.length = true := by decide +kernel

theorem r27e0_1_points : r27e0_1.points 0 r27e0_1.skip.length = true := by decide +kernel

theorem r28e0_0_points : r28e0_0.points 0 r28e0_0.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
