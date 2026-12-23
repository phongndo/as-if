import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_2_80 : ∃ S, polarOk 2 12 9 4 80 S = true := ⟨[[(14, [6503]), (16, [61356])], [(15, [64259]), (16, [55003])], [(12, [34903])]], by decide +kernel⟩

theorem polar_2_84 : ∃ S, polarOk 2 12 9 4 84 S = true := ⟨[[], [(4, [61082])], [], [(12, [53684]), (15, [59246])]], by decide +kernel⟩

theorem polar_2_88 : ∃ S, polarOk 2 12 9 4 88 S = true := ⟨[[(3, [27659, 46760]), (11, [57052])], [(12, [40337]), (14, [49464])], [(12, [38879]), (16, [29047])], [(10, [42309])]], by decide +kernel⟩

theorem polar_2_92 : ∃ S, polarOk 2 12 9 4 92 S = true := ⟨[[(12, [52291]), (17, [60472])], [], [(9, [36598]), (14, [22039])], [(3, [14300]), (10, [20213]), (13, [40721])]], by decide +kernel⟩


end AsIf.Tgamma
