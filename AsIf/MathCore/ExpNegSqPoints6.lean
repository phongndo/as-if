import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep8
import AsIf.MathCore.ExpNegSqSweep9

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e6_0_points : r21e6_0.points 0 r21e6_0.skip.length = true := by decide +kernel

theorem r21e6_1_points : r21e6_1.points 0 r21e6_1.skip.length = true := by decide +kernel

theorem r21e6_2_points : r21e6_2.points 0 r21e6_2.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
