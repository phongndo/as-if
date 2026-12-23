import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_3_0 : ∃ S, polarOk 3 7 5 8 0 S = true := ⟨[[], [], [(5, [38805]), (7, [55371])], [], [(1, [56871])], [(5, [3194]), (6, [60259]), (7, [37248]), (9, [2850, 12812])], [], [(1, [58146]), (2, [25114])]], by decide +kernel⟩

theorem polar_3_8 : ∃ S, polarOk 3 7 5 8 8 S = true := ⟨[[], [(2, [37902])], [(6, [23403])], [], [(4, [58244]), (7, [27275])], [(9, [21804])], [(4, [23227]), (6, [39471])]], by decide +kernel⟩

theorem polar_3_16 : ∃ S, polarOk 3 7 5 8 16 S = true := ⟨[[(0, [23294]), (8, [8601, 47021]), (9, [7493])], [], [(7, [42197])], [(2, [4536])], [(0, [20188])], [(5, [62724]), (7, [20578])], [], [(0, [54451]), (5, [53986])]], by decide +kernel⟩

theorem polar_3_24 : ∃ S, polarOk 3 7 5 8 24 S = true := ⟨[[], [(2, [28925]), (3, [12501]), (9, [57234])], [], [(7, [3524, 26215])], [], [(5, [8286, 16536])], [(5, [23809])]], by decide +kernel⟩


end AsIf.Tgamma
