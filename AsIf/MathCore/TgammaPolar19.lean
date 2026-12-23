import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_48 : ∃ S, polarOk 1 21 28 4 48 S = true := ⟨[[(31, [36929]), (32, [39360])], [(28, [34109]), (29, [31107])], [(33, [30892]), (35, [53727])], [(2, [13956]), (21, [8372]), (31, [36870])]], by decide +kernel⟩

theorem polar_1_52 : ∃ S, polarOk 1 21 28 4 52 S = true := ⟨[[], [(4, [9972])], [(5, [59271])]], by decide +kernel⟩


end AsIf.Tgamma
