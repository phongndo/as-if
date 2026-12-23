import AsIf.MathCore.AsinhFar

/-! No unlisted midpoint of `asinhf` and `acoshf` lies near the image of an input, part 4. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem far7_clear : far7.all (·.swept) = true := by decide +kernel
theorem far8_clear : far8.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
