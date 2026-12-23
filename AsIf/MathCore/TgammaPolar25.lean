import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_96 : ∃ S, polarOk 1 21 28 4 96 S = true := ⟨[[(3, [8429]), (27, [21621])], [(4, [23079]), (27, [13963]), (28, [24480]), (31, [60159])], [(27, [21619]), (31, [62287]), (33, [51822])], [(28, [48101]), (33, [6466])]], by decide +kernel⟩

theorem polar_1_100 : ∃ S, polarOk 1 21 28 4 100 S = true := ⟨[[(52, [456])], [(23, [36816])], [(29, [44678])]], by decide +kernel⟩


end AsIf.Tgamma
