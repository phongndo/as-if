import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_24 : ∃ S, polarOk 1 21 28 4 24 S = true := ⟨[[(26, [26521]), (27, [26521]), (32, [39330])], [], [(1, [61975]), (5, [57103])], [(1, [26760]), (2, [16468]), (26, [60079]), (27, [60079]), (28, [24578]), (31, [11259, 50350]), (33, [9101])]], by decide +kernel⟩

theorem polar_1_28 : ∃ S, polarOk 1 21 28 4 28 S = true := ⟨[[], [(5, [45492]), (28, [10609]), (33, [13777])], [], [(30, [10402]), (32, [34982])]], by decide +kernel⟩


end AsIf.Tgamma
