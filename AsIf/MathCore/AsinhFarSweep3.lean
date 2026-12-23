import AsIf.MathCore.AsinhFar

/-! No unlisted midpoint of `asinhf` and `acoshf` lies near the image of an input, part 3. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem far5_clear : far5.all (·.swept) = true := by decide +kernel
theorem far6_clear : far6.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
