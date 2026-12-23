import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_64 : ∃ S, polarOk 1 21 28 4 64 S = true := ⟨[[(30, [57536])], [(55, [193])], [(27, [15811])]], by decide +kernel⟩

theorem polar_1_68 : ∃ S, polarOk 1 21 28 4 68 S = true := ⟨[[(1, [5520]), (28, [27171])], [(4, [21618])], [(9, [31913]), (28, [44025])], [(31, [37722])]], by decide +kernel⟩


end AsIf.Tgamma
