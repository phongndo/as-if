import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_0 : ∃ S, polarOk 1 21 28 4 0 S = true := ⟨[[(28, [60059]), (30, [11474, 13572])], [(3, [4842])], [], [(30, [7444]), (31, [61854]), (33, [11036])]], by decide +kernel⟩

theorem polar_1_4 : ∃ S, polarOk 1 21 28 4 4 S = true := ⟨[[(0, [12103]), (5, [32160]), (30, [52817]), (33, [63120])], [(4, [41867]), (39, [64244])], [(2, [19364]), (26, [39187]), (27, [39187])], [(26, [52293]), (27, [52293]), (28, [46600]), (30, [51965]), (31, [16945])]], by decide +kernel⟩


end AsIf.Tgamma
