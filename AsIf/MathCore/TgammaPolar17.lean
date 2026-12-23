import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_32 : ∃ S, polarOk 1 21 28 4 32 S = true := ⟨[[(23, [5073]), (26, [56785]), (27, [56785])], [(29, [17010]), (33, [10160])], [(26, [19703]), (27, [19703]), (28, [18538]), (33, [59076])]], by decide +kernel⟩

theorem polar_1_36 : ∃ S, polarOk 1 21 28 4 36 S = true := ⟨[[(4, [63802]), (33, [28886])], [], [(26, [17567]), (27, [17567]), (28, [2969])], [(3, [94, 52875, 56568]), (32, [19539, 46031])]], by decide +kernel⟩


end AsIf.Tgamma
