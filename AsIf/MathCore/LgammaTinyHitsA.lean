import AsIf.MathCore.LgammaWalks

/-! The listed inputs of the walks for `|x| < 2^-38`. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (withLog)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

theorem hits4_0 : hitsOk walk4 0 = true := by decide +kernel
theorem hits4_1 : hitsOk walk4 1 = true := by decide +kernel
theorem hits4_2 : hitsOk walk4 2 = true := by decide +kernel
theorem hits4_3 : hitsOk walk4 3 = true := by decide +kernel
theorem hits4_4 : hitsOk walk4 4 = true := by decide +kernel
theorem hits4_5 : hitsOk walk4 5 = true := by decide +kernel
theorem hits4_6 : hitsOk walk4 6 = true := by decide +kernel

theorem hits4 : ∀ i < 7, hitsOk walk4 i = true
  | 0, _ => hits4_0
  | 1, _ => hits4_1
  | 2, _ => hits4_2
  | 3, _ => hits4_3
  | 4, _ => hits4_4
  | 5, _ => hits4_5
  | 6, _ => hits4_6
  | _+7, h => absurd h (by omega)

theorem hits5_0 : hitsOk walk5 0 = true := by decide +kernel
theorem hits5_1 : hitsOk walk5 1 = true := by decide +kernel
theorem hits5_2 : hitsOk walk5 2 = true := by decide +kernel
theorem hits5_3 : hitsOk walk5 3 = true := by decide +kernel
theorem hits5_4 : hitsOk walk5 4 = true := by decide +kernel
theorem hits5_5 : hitsOk walk5 5 = true := by decide +kernel
theorem hits5_6 : hitsOk walk5 6 = true := by decide +kernel
theorem hits5_7 : hitsOk walk5 7 = true := by decide +kernel
theorem hits5_8 : hitsOk walk5 8 = true := by decide +kernel
theorem hits5_9 : hitsOk walk5 9 = true := by decide +kernel
theorem hits5_10 : hitsOk walk5 10 = true := by decide +kernel
theorem hits5_11 : hitsOk walk5 11 = true := by decide +kernel
theorem hits5_12 : hitsOk walk5 12 = true := by decide +kernel
theorem hits5_13 : hitsOk walk5 13 = true := by decide +kernel
theorem hits5_14 : hitsOk walk5 14 = true := by decide +kernel
theorem hits5_15 : hitsOk walk5 15 = true := by decide +kernel
theorem hits5_16 : hitsOk walk5 16 = true := by decide +kernel

theorem hits5 : ∀ i < 17, hitsOk walk5 i = true
  | 0, _ => hits5_0
  | 1, _ => hits5_1
  | 2, _ => hits5_2
  | 3, _ => hits5_3
  | 4, _ => hits5_4
  | 5, _ => hits5_5
  | 6, _ => hits5_6
  | 7, _ => hits5_7
  | 8, _ => hits5_8
  | 9, _ => hits5_9
  | 10, _ => hits5_10
  | 11, _ => hits5_11
  | 12, _ => hits5_12
  | 13, _ => hits5_13
  | 14, _ => hits5_14
  | 15, _ => hits5_15
  | 16, _ => hits5_16
  | _+17, h => absurd h (by omega)

end AsIf.Lgamma
