import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_2_48 : ∃ S, polarOk 2 12 9 4 48 S = true := ⟨[[(11, [11269]), (14, [34558]), (15, [60885])], [(6, [23448]), (7, [29704])], [], [(0, [44584])]], by decide +kernel⟩

theorem polar_2_52 : ∃ S, polarOk 2 12 9 4 52 S = true := ⟨[[(4, [216])], [(2, [50573]), (5, [15467]), (14, [26887])], [(8, [6978])], [(10, [11257]), (15, [48293])]], by decide +kernel⟩

theorem polar_2_56 : ∃ S, polarOk 2 12 9 4 56 S = true := ⟨[[(6, [39564])], [(1, [7542]), (6, [46100]), (17, [34419])], [(8, [9127]), (12, [22532]), (17, [25596])], [(1, [15983]), (7, [41888]), (11, [11448])]], by decide +kernel⟩

theorem polar_2_60 : ∃ S, polarOk 2 12 9 4 60 S = true := ⟨[[(7, [61123]), (8, [59386]), (17, [1273])], [(12, [5604])], [(12, [37766]), (14, [22788]), (15, [51541])], [(3, [55421]), (7, [23602]), (11, [6742])]], by decide +kernel⟩


end AsIf.Tgamma
