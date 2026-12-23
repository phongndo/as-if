import AsIf.MathCore.LgammaWalks

/-! The listed inputs of the walks for `|x| < 2^-38`. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (withLog)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

theorem hits6_0 : hitsOk walk6 0 = true := by decide +kernel
theorem hits6_1 : hitsOk walk6 1 = true := by decide +kernel
theorem hits6_2 : hitsOk walk6 2 = true := by decide +kernel
theorem hits6_3 : hitsOk walk6 3 = true := by decide +kernel
theorem hits6_4 : hitsOk walk6 4 = true := by decide +kernel
theorem hits6_5 : hitsOk walk6 5 = true := by decide +kernel
theorem hits6_6 : hitsOk walk6 6 = true := by decide +kernel
theorem hits6_7 : hitsOk walk6 7 = true := by decide +kernel
theorem hits6_8 : hitsOk walk6 8 = true := by decide +kernel
theorem hits6_9 : hitsOk walk6 9 = true := by decide +kernel
theorem hits6_10 : hitsOk walk6 10 = true := by decide +kernel
theorem hits6_11 : hitsOk walk6 11 = true := by decide +kernel
theorem hits6_12 : hitsOk walk6 12 = true := by decide +kernel
theorem hits6_13 : hitsOk walk6 13 = true := by decide +kernel
theorem hits6_14 : hitsOk walk6 14 = true := by decide +kernel
theorem hits6_15 : hitsOk walk6 15 = true := by decide +kernel
theorem hits6_16 : hitsOk walk6 16 = true := by decide +kernel

theorem hits6 : ∀ i < 17, hitsOk walk6 i = true
  | 0, _ => hits6_0
  | 1, _ => hits6_1
  | 2, _ => hits6_2
  | 3, _ => hits6_3
  | 4, _ => hits6_4
  | 5, _ => hits6_5
  | 6, _ => hits6_6
  | 7, _ => hits6_7
  | 8, _ => hits6_8
  | 9, _ => hits6_9
  | 10, _ => hits6_10
  | 11, _ => hits6_11
  | 12, _ => hits6_12
  | 13, _ => hits6_13
  | 14, _ => hits6_14
  | 15, _ => hits6_15
  | 16, _ => hits6_16
  | _+17, h => absurd h (by omega)

end AsIf.Lgamma
