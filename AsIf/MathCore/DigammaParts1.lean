import AsIf.MathCore.DigammaParts

/-! The polynomials between 1 and 2 are close to the digamma function. -/

namespace AsIf.Digamma
set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

theorem away_12a : (cells12a.all fun r => (piece T12 4 6 10 r).away 5120) = true := by decide +kernel
theorem away_12b : (cells12b.all fun r => (piece T12 4 6 10 r).away 5120) = true := by decide +kernel
theorem root_12 : pieceRoot.root (2^122) 5120 = true := by decide +kernel

end AsIf.Digamma
