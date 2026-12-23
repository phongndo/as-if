import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_80 : ∃ S, polarOk 1 21 28 4 80 S = true := ⟨[[(2, [33064]), (27, [44057, 56589]), (30, [11264])], [(0, [60996])], [(27, [23845])]], by decide +kernel⟩

theorem polar_1_84 : ∃ S, polarOk 1 21 28 4 84 S = true := ⟨[[(4, [64088]), (27, [15683]), (30, [11287, 25303])], [(2, [16532])], [(32, [61305])], [(3, [4692])]], by decide +kernel⟩


end AsIf.Tgamma
