import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep11
import AsIf.MathCore.ExpNegSqSweep12

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e6_6_points : r21e6_6.points 0 r21e6_6.skip.length = true := by decide +kernel

theorem r21e6_7_points : r21e6_7.points 0 r21e6_7.skip.length = true := by decide +kernel

theorem r21e6_8_points : r21e6_8.points 0 r21e6_8.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
