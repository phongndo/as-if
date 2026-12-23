import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_2_96 : ∃ S, polarOk 2 12 9 4 96 S = true := ⟨[[(13, [35494])], [], [(16, [3483])], [(6, [15192]), (16, [9108])]], by decide +kernel⟩

theorem polar_2_100 : ∃ S, polarOk 2 12 9 4 100 S = true := ⟨[[(7, [1650]), (12, [31941]), (17, [31308, 57469])], [(3, [34482]), (16, [44009])], [(17, [53680])], [(8, [20470]), (12, [34432])]], by decide +kernel⟩

theorem polar_2_104 : ∃ S, polarOk 2 12 9 4 104 S = true := ⟨[[], [(0, [48118]), (11, [50617])], [(4, [30450]), (13, [49516])]], by decide +kernel⟩

theorem polar_2_108 : ∃ S, polarOk 2 12 9 4 108 S = true := ⟨[[(10, [20444])], [], [(9, [34438])], [(16, [32372])]], by decide +kernel⟩


end AsIf.Tgamma
