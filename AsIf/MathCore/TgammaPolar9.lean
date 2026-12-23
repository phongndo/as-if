import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_2_64 : ∃ S, polarOk 2 12 9 4 64 S = true := ⟨[[(14, [38807]), (15, [1267])], [], [], [(2, [15947]), (6, [10011])]], by decide +kernel⟩

theorem polar_2_68 : ∃ S, polarOk 2 12 9 4 68 S = true := ⟨[[(9, [39663]), (16, [62885])], [(0, [60655]), (1, [44383]), (11, [64819])], [(0, [6442]), (12, [16991])], [(3, [42407]), (5, [46557]), (15, [63440])]], by decide +kernel⟩

theorem polar_2_72 : ∃ S, polarOk 2 12 9 4 72 S = true := ⟨[[(1, [49114]), (10, [30025]), (16, [16804]), (17, [1443])], [(12, [29639, 32280])], [(12, [59441])], [(8, [16019]), (12, [6324])]], by decide +kernel⟩

theorem polar_2_76 : ∃ S, polarOk 2 12 9 4 76 S = true := ⟨[[(15, [59491])], [(0, [15311])], [(13, [14593])], [(0, [46885])]], by decide +kernel⟩


end AsIf.Tgamma
