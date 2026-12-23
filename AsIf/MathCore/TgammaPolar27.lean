import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_112 : ∃ S, polarOk 1 21 28 4 112 S = true := ⟨[[(2, [62493]), (5, [52340]), (27, [4081, 10811, 65295])], [(0, [14545]), (50, [35843])], [(29, [12741])]], by decide +kernel⟩

theorem polar_1_116 : ∃ S, polarOk 1 21 28 4 116 S = true := ⟨[[(31, [58945])], [(1, [11869]), (3, [4882]), (30, [39851]), (31, [30452])], [(29, [36036])], [(29, [7806])]], by decide +kernel⟩


end AsIf.Tgamma
