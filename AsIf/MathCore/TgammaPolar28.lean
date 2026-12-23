import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_120 : ∃ S, polarOk 1 21 28 4 120 S = true := ⟨[[], [], [], [(30, [54083])]], by decide +kernel⟩

theorem polar_1_124 : ∃ S, polarOk 1 21 28 4 124 S = true := ⟨[[(27, [12855])], [(45, [19667])], [(2, [17921]), (3, [36761]), (5, [55794]), (27, [511]), (28, [32906])], [(0, [34174]), (1, [55408]), (3, [30659]), (5, [30151, 61899]), (21, [42563]), (24, [65533]), (27, [65535])]], by decide +kernel⟩


end AsIf.Tgamma
