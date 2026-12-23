import AsIf.MathCore.DigammaParts

/-! The polynomials between 2 and 4 are close to the digamma function. -/

namespace AsIf.Digamma
set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

theorem close_24a : ((cells24.take 16).all fun r => (piece T24 2 6 10 r).close 9216) = true := by decide +kernel
theorem close_24b : ((cells24.drop 16).all fun r => (piece T24 2 6 10 r).close 9216) = true := by decide +kernel
theorem close_24 : (cells24.all fun r => (piece T24 2 6 10 r).close 9216) = true := by
  rw [← List.take_append_drop 16 cells24, List.all_append, close_24a, close_24b]; rfl

end AsIf.Digamma
