import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_56 : ∃ S, polarOk 1 21 28 4 56 S = true := ⟨[[(0, [23859]), (14, [48552]), (26, [19091]), (27, [19091]), (28, [11115]), (31, [20632])], [(31, [39599])], [(1, [45857])], [(28, [23738]), (31, [13000])]], by decide +kernel⟩

theorem polar_1_60 : ∃ S, polarOk 1 21 28 4 60 S = true := ⟨[[(1, [6859]), (4, [12174])]], by decide +kernel⟩


end AsIf.Tgamma
