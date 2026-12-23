import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_3_32 : ∃ S, polarOk 3 7 5 8 32 S = true := ⟨[[(1, [64877]), (3, [54874]), (6, [53185]), (7, [13486]), (9, [22021])], [(3, [4408]), (5, [14843]), (8, [44571])], [(3, [40256])], [(1, [43464]), (3, [57118])], [], [(2, [19607])], [(9, [36578])], [(5, [21668])]], by decide +kernel⟩

theorem polar_3_40 : ∃ S, polarOk 3 7 5 8 40 S = true := ⟨[[], [(4, [29816])], [], [(5, [17169])], [(2, [876])], [], [(5, [20841])]], by decide +kernel⟩

theorem polar_3_48 : ∃ S, polarOk 3 7 5 8 48 S = true := ⟨[[], [(2, [19672])], [(8, [62793])], [(8, [49272])], [], [], [(4, [11117])], [(6, [28016])]], by decide +kernel⟩

theorem polar_3_56 : ∃ S, polarOk 3 7 5 8 56 S = true := ⟨[[], [(9, [30770])], [(3, [12883]), (6, [38992])], [(3, [42529])], [(6, [41712]), (8, [25009])], [], [(0, [34852])], [(8, [48172])]], by decide +kernel⟩


end AsIf.Tgamma
