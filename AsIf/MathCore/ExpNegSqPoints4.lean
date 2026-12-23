import AsIf.MathCore.ExpNegSqMain
import AsIf.MathCore.ExpNegSqSweep5
import AsIf.MathCore.ExpNegSqSweep6

/-! Skipped inputs of `exp_neg_sqf`, run one by one. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e5_1_points : r21e5_1.points 0 r21e5_1.skip.length = true := by decide +kernel

theorem r21e5_2_points : r21e5_2.points 0 r21e5_2.skip.length = true := by decide +kernel

theorem r21e5_3_points : r21e5_3.points 0 r21e5_3.skip.length = true := by decide +kernel

end AsIf.ExpNegSq
