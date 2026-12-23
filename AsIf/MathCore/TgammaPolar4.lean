import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_3_96 : ∃ S, polarOk 3 7 5 8 96 S = true := ⟨[[], [(9, [60620])], [(3, [3588])], [(0, [10367])], [(4, [31686])], [(5, [46475]), (9, [30885, 58208])], [], [(7, [33049, 48190])]], by decide +kernel⟩

theorem polar_3_104 : ∃ S, polarOk 3 7 5 8 104 S = true := ⟨[[(0, [48202]), (1, [15391]), (2, [44030])], [], [(8, [32126])], [(8, [56417])], [(1, [14969])], [(9, [26654])], [(9, [18877])]], by decide +kernel⟩

theorem polar_3_112 : ∃ S, polarOk 3 7 5 8 112 S = true := ⟨[[(5, [36000])], [(9, [11393])], [(0, [25081]), (5, [17176, 31241]), (6, [48037])], [(6, [29612])], [], [(1, [27577])], [], [(1, [22199])]], by decide +kernel⟩

theorem polar_3_120 : ∃ S, polarOk 3 7 5 8 120 S = true := ⟨[[], [], [], [(0, [46448]), (9, [35479])], [(4, [35760]), (6, [10025, 10188]), (8, [23818])], [(9, [87])]], by decide +kernel⟩


end AsIf.Tgamma
