import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_72 : ∃ S, polarOk 1 21 28 4 72 S = true := ⟨[[(5, [30137]), (28, [53717]), (32, [49868])], [(5, [20351]), (12, [4937]), (28, [7817]), (31, [23984]), (33, [48724])], [(31, [46605])], [(1, [38477]), (3, [65270]), (4, [34576]), (33, [59693])]], by decide +kernel⟩

theorem polar_1_76 : ∃ S, polarOk 1 21 28 4 76 S = true := ⟨[[(1, [6180]), (30, [41915])], [], [(29, [49467]), (30, [64138])], [(1, [42272]), (10, [18667]), (24, [47672])]], by decide +kernel⟩


end AsIf.Tgamma
