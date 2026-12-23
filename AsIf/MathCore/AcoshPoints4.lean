import AsIf.MathCore.AcoshRuns

/-! The function is right at the inputs near the listed midpoints, part 4. -/

namespace AsIf.Acosh
open Asinh
set_option maxRecDepth 100000
set_option Elab.async false

theorem far4_right : far4.all (·.right good) = true := by decide +kernel
theorem far5_right : far5.all (·.right good) = true := by decide +kernel
theorem far6_right : far6.all (·.right good) = true := by decide +kernel

end AsIf.Acosh
