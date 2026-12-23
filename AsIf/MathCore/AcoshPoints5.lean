import AsIf.MathCore.AcoshRuns

/-! The function is right at the inputs near the listed midpoints, part 5. -/

namespace AsIf.Acosh
open Asinh
set_option maxRecDepth 100000
set_option Elab.async false

theorem far7_right : far7.all (·.right good) = true := by decide +kernel
theorem far8_right : far8.all (·.right good) = true := by decide +kernel

end AsIf.Acosh
