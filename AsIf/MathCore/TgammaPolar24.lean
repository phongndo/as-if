import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_88 : ∃ S, polarOk 1 21 28 4 88 S = true := ⟨[[(29, [44401]), (30, [29710])], [], [(33, [20124])]], by decide +kernel⟩

theorem polar_1_92 : ∃ S, polarOk 1 21 28 4 92 S = true := ⟨[[(4, [23336]), (27, [9181])], [(2, [48625])], [(23, [39888]), (27, [34473]), (31, [11938])], [(0, [41659])]], by decide +kernel⟩


end AsIf.Tgamma
