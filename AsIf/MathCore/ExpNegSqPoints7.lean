import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep10
import AsIf.MathCore.ExpNegSqSweep11

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e6_3_points : r21e6_3.points 0 r21e6_3.skip.length = true := by decide +kernel

theorem r21e6_4_points : r21e6_4.points 0 r21e6_4.skip.length = true := by decide +kernel

theorem r21e6_5_points : r21e6_5.points 0 r21e6_5.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
