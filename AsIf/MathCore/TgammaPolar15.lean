import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_16 : ∃ S, polarOk 1 21 28 4 16 S = true := ⟨[[(2, [1052]), (3, [45947]), (26, [39177]), (27, [39177]), (30, [48655]), (33, [12501])], [(5, [13975]), (28, [60613]), (33, [21841]), (37, [33897])], [(17, [62821]), (30, [34470]), (52, [43947])], [(5, [61390]), (28, [8927]), (32, [58329]), (35, [36193])]], by decide +kernel⟩

theorem polar_1_20 : ∃ S, polarOk 1 21 28 4 20 S = true := ⟨[[(1, [6835]), (29, [29286]), (52, [61701])], [], [(4, [65230]), (30, [7773, 49201]), (31, [40485])], [(2, [56083]), (31, [27026])]], by decide +kernel⟩


end AsIf.Tgamma
