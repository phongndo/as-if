import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep2
import AsIf.MathCore.ExpNegSqSweep3

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e7_3_points : r20e7_3.points 0 r20e7_3.skip.length = true := by decide +kernel

theorem r20e7_4_points : r20e7_4.points 0 r20e7_4.skip.length = true := by decide +kernel

theorem r20e7_5_points : r20e7_5.points 0 r20e7_5.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
