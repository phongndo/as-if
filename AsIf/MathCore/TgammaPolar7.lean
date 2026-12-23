import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_2_32 : ∃ S, polarOk 2 12 9 4 32 S = true := ⟨[[(1, [266]), (4, [29729]), (9, [25332]), (11, [46981])], [(9, [26565]), (12, [54487])], [(4, [3932]), (8, [21926, 59658])], [(9, [18742])]], by decide +kernel⟩

theorem polar_2_36 : ∃ S, polarOk 2 12 9 4 36 S = true := ⟨[[(8, [12089]), (11, [15590])], [(5, [44507]), (16, [10380])], [(1, [38133]), (5, [25385])], [(5, [28679, 53625]), (7, [57361]), (16, [19300])]], by decide +kernel⟩

theorem polar_2_40 : ∃ S, polarOk 2 12 9 4 40 S = true := ⟨[[(2, [17583]), (6, [30854]), (9, [20153]), (16, [63352])], [(4, [59123]), (8, [64670]), (14, [41933])], [(16, [41141])], [(6, [21580]), (15, [29351]), (17, [1699])]], by decide +kernel⟩

theorem polar_2_44 : ∃ S, polarOk 2 12 9 4 44 S = true := ⟨[[(16, [19583])], [(4, [58113]), (15, [47581])], [(6, [20348]), (7, [8826]), (13, [2294]), (14, [54738])], [(3, [52191]), (9, [28756]), (11, [35561, 63525])]], by decide +kernel⟩


end AsIf.Tgamma
