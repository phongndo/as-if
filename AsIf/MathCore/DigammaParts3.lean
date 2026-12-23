import AsIf.MathCore.DigammaParts

/-! The polynomials between 4 and 6 are close to the digamma function. -/

namespace AsIf.Digamma
set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

theorem close_46 : (cells46.all fun r => (piece T46 2 10 8 r).close 3072) = true := by decide +kernel

end AsIf.Digamma
