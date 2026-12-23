import AsIf.MathCore.AsinhFar

/-! No unlisted midpoint of `asinhf` and `acoshf` lies near the image of an input, part 1. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem far0_clear : far0.all (·.swept) = true := by decide +kernel
theorem far1_clear : far1.all (·.swept) = true := by decide +kernel
theorem far2_clear : far2.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
