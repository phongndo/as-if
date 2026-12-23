import AsIf.MathCore.TgammaRuns

/-! `|Γ(x)|` for `1/64 ≤ |x| < 1`, one binade at a time. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

def edge_n5a : Plain := ⟨168, 14, 6, 94, true, 4, 10, 4, 0, 0, 0,
    [(94211, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, [4724])], [], [], [], [], [], [(0, [10362])], [], [], [(0, [12714])], [], [(0, [5241])]]), (94211, []), (94211, [[], [], [(0, [7203])]]), (94211, []), (94211, [[], [], [], [], [], [], [], [], [(0, [13326])]]), (94211, [[], [], [], [], [(0, [3566])], [], [], [], [], [], [(0, [13626])]]), (94211, [[], [], [], [(0, [8585])]]), (94211, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, [13487])], [], [], [], [], [(0, [2238])]])]⟩

theorem edge_n5a_ok : edgeOk true 5 edge_n5a = true := by decide +kernel

def edge_n5b : Plain := ⟨168, 14, 6, 94, true, 4, 10, 4, 0, 0, 8,
    [(94211, []), (94211, []), (94211, [[], [], [], [], [], [], [], [], [(0, [7688])]]), (94211, []), (94211, []), (94211, []), (94211, [[], [], [], [], [(0, [3412])], [], [], [], [], [], [], [], [], [], [], [], [], [(0, [4647])]]), (94211, [[], [], [], [], [], [], [], [(0, [698])]])]⟩

theorem edge_n5b_ok : edgeOk true 5 edge_n5b = true := by decide +kernel

theorem edge_n5 : ∃ L, chain 0 L (2^23) = true ∧ ∀ h ∈ L, edgeOk true 5 h = true := ⟨[edge_n5a, edge_n5b], by decide +kernel, pair_all edge_n5a_ok edge_n5b_ok⟩


end AsIf.Tgamma
