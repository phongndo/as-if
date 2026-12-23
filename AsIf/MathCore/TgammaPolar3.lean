import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_3_64 : ∃ S, polarOk 3 7 5 8 64 S = true := ⟨[[(2, [29422])], [], [(0, [22122]), (1, [18599, 49520]), (5, [57949]), (9, [54535])], [(5, [45693])], [(9, [37679])], [(8, [44065])], [(4, [30]), (9, [18228])], [(0, [41525]), (3, [34973])]], by decide +kernel⟩

theorem polar_3_72 : ∃ S, polarOk 3 7 5 8 72 S = true := ⟨[[], [(6, [48685, 62701])], [(6, [2258])], [], [], [], [(7, [35031]), (8, [45937])], [(0, [19191, 49993]), (6, [61566])]], by decide +kernel⟩

theorem polar_3_80 : ∃ S, polarOk 3 7 5 8 80 S = true := ⟨[[(5, [41869])], [], [], [], [(5, [22823]), (6, [6651])], [(6, [34051, 53263])], [], [(5, [7382]), (6, [39627])]], by decide +kernel⟩

theorem polar_3_88 : ∃ S, polarOk 3 7 5 8 88 S = true := ⟨[[(3, [35883])], [(8, [58475])], [(5, [21885])], [], [(4, [8612])], [(1, [21909])], [(6, [55657])], [(6, [40449])]], by decide +kernel⟩


end AsIf.Tgamma
