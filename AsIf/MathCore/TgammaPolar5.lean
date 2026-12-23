import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_2_0 : ∃ S, polarOk 2 12 9 4 0 S = true := ⟨[[(9, [41226]), (10, [36143]), (13, [15975, 60177]), (16, [349])], [(0, [29781]), (10, [13249]), (13, [59432])], [(11, [24404])], [(10, [27337])]], by decide +kernel⟩

theorem polar_2_4 : ∃ S, polarOk 2 12 9 4 4 S = true := ⟨[[(5, [63802]), (6, [64136])], [(8, [55615]), (12, [45381])], [(0, [11157]), (3, [7392]), (8, [13991]), (9, [55914]), (10, [38510]), (11, [63945]), (16, [28362])], [(16, [10854, 41624])]], by decide +kernel⟩

theorem polar_2_8 : ∃ S, polarOk 2 12 9 4 8 S = true := ⟨[[(0, [31340]), (3, [62807]), (5, [54425])], [(4, [6083]), (5, [54407])]], by decide +kernel⟩

theorem polar_2_12 : ∃ S, polarOk 2 12 9 4 12 S = true := ⟨[[(13, [27417])], [(9, [53886]), (16, [64540])], [(3, [35091, 60671]), (10, [40670]), (13, [55166])], [(3, [31902]), (5, [54852])]], by decide +kernel⟩


end AsIf.Tgamma
