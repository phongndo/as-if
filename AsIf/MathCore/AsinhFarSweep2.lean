import AsIf.MathCore.AsinhFar

/-! No unlisted midpoint of `asinhf` and `acoshf` lies near the image of an input, part 2. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem far3_clear : far3.all (·.swept) = true := by decide +kernel
theorem far4_clear : far4.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
