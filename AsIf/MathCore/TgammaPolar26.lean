import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_104 : ∃ S, polarOk 1 21 28 4 104 S = true := ⟨[[(28, [60397]), (32, [17566])], [], [(2, [14590])]], by decide +kernel⟩

theorem polar_1_108 : ∃ S, polarOk 1 21 28 4 108 S = true := ⟨[[(0, [62438]), (27, [32455])], [(3, [59444]), (30, [42419])], [(15, [21326]), (27, [19397]), (30, [35018])], [(3, [7531, 38266]), (28, [11783]), (43, [41603])]], by decide +kernel⟩


end AsIf.Tgamma
