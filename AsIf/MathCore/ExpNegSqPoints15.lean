import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep22
import AsIf.MathCore.ExpNegSqSweep23

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r23e2_4_points : r23e2_4.points 0 r23e2_4.skip.length = true := by decide +kernel

theorem r24e0_0_points : r24e0_0.points 0 r24e0_0.skip.length = true := by decide +kernel

theorem r24e0_1_points : r24e0_1.points 0 r24e0_1.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
