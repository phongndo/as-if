import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_1_40 : ∃ S, polarOk 1 21 28 4 40 S = true := ⟨[[(8, [24949]), (17, [37478]), (18, [20596]), (32, [58891])], [(32, [42838])], [(2, [49510]), (31, [46720])], [(26, [35809]), (27, [35809]), (30, [63817])]], by decide +kernel⟩

theorem polar_1_44 : ∃ S, polarOk 1 21 28 4 44 S = true := ⟨[[(29, [7078]), (32, [34553])], [(26, [4967]), (27, [4967]), (29, [51781]), (33, [26476])], [], [(1, [22637]), (28, [17653])]], by decide +kernel⟩


end AsIf.Tgamma
