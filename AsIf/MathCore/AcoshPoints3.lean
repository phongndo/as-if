import AsIf.MathCore.AcoshRuns

/-! The function is right at the inputs near the listed midpoints, part 3. -/

namespace AsIf.Acosh
open Asinh
set_option maxRecDepth 100000
set_option Elab.async false

theorem near40_right : near40.all (·.right good) = true := by decide +kernel
theorem near41_right : near41.all (·.right good) = true := by decide +kernel
theorem far0_right : far0.all (·.right good) = true := by decide +kernel
theorem far1_right : far1.all (·.right good) = true := by decide +kernel
theorem far2_right : far2.all (·.right good) = true := by decide +kernel
theorem far3_right : far3.all (·.right good) = true := by decide +kernel

end AsIf.Acosh
