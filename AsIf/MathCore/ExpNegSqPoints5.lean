import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep7
import AsIf.MathCore.ExpNegSqSweep8

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e5_4_points : r21e5_4.points 0 r21e5_4.skip.length = true := by decide +kernel

theorem r21e5_5_points : r21e5_5.points 0 r21e5_5.skip.length = true := by decide +kernel

theorem r21e5_6_points : r21e5_6.points 0 r21e5_6.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
