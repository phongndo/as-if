import AsIf.MathCore.DigammaParts

/-! The polynomials between 6 and 10 are close to the digamma function. -/

namespace AsIf.Digamma
set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

theorem close_610a : ((cells610.take 22).all fun r => (piece T610 1 8 8 r).close 10240) = true := by decide +kernel
theorem close_610b : ((cells610.drop 22).all fun r => (piece T610 1 8 8 r).close 10240) = true := by decide +kernel
theorem close_610 : (cells610.all fun r => (piece T610 1 8 8 r).close 10240) = true := by
  rw [← List.take_append_drop 22 cells610, List.all_append, close_610a, close_610b]; rfl

end AsIf.Digamma
