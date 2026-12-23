import AsIf.MathCore.TgammaRuns

/-! `|Γ(x)|` for `1/64 ≤ |x| < 1`, one binade at a time. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

def edge_p2a : Plain := ⟨158, 13, 6, 90, true, 5, 9, 4, 4, 0, 0,
    [(69635, []), (69635, []), (69635, []), (69635, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, [6215])]]), (69635, []), (69635, []), (69635, []), (69635, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, [1870])]]), (69635, [[], [], [], [], [], [], [], [], [], [], [], [(0, [5049])], [(0, [3336])]]), (69635, []), (69635, []), (69635, [[], [], [(0, [4272])]]), (69635, []), (69635, []), (69635, []), (69635, [])]⟩

theorem edge_p2a_ok : edgeOk false 2 edge_p2a = true := by decide +kernel

def edge_p2b : Plain := ⟨158, 13, 6, 90, true, 5, 9, 4, 4, 0, 16,
    [(69635, [[(0, [6504])], [], [], [], [], [], [], [(0, [1786])]]), (69635, []), (69635, []), (69635, [[], [], [], [], [], [], [], [(0, [7220])]]), (69635, []), (69635, []), (69635, []), (69635, []), (69635, []), (69635, []), (69635, []), (69635, []), (69635, [[], [], [], [], [], [], [], [], [], [], [], [], [(0, [6706])], [], [(0, [7419])]]), (69635, []), (69635, []), (69635, [])]⟩

theorem edge_p2b_ok : edgeOk false 2 edge_p2b = true := by decide +kernel

theorem edge_p2 : ∃ L, chain 0 L (2^23) = true ∧ ∀ h ∈ L, edgeOk false 2 h = true := ⟨[edge_p2a, edge_p2b], by decide +kernel, pair_all edge_p2a_ok edge_p2b_ok⟩


end AsIf.Tgamma
