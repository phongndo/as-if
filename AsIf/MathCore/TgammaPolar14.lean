import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_8 : ∃ S, polarOk 1 21 28 4 8 S = true := ⟨[[], [(0, [13144]), (3, [35391])], [(29, [55876]), (40, [13960])], [(3, [16753]), (28, [19462])]], by decide +kernel⟩

theorem polar_1_12 : ∃ S, polarOk 1 21 28 4 12 S = true := ⟨[[(31, [62260])], [(29, [54975]), (30, [16052]), (32, [17547])], [(26, [64067]), (27, [64067]), (30, [32793]), (33, [10775])], [(33, [17320])]], by decide +kernel⟩


end AsIf.Tgamma
