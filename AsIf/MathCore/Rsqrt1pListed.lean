import AsIf.MathCore.Rsqrt1pPosPoints1
import AsIf.MathCore.Rsqrt1pPosPoints2
import AsIf.MathCore.Rsqrt1pPosPoints3
import AsIf.MathCore.Rsqrt1pPosPoints4
import AsIf.MathCore.Rsqrt1pNegPoints1

/-! All inputs of `as_if_rsqrt1pf_cr` that are checked directly. -/

namespace AsIf.Rsqrt1p
open Alg MathCore

set_option maxRecDepth 8000

theorem points_pos : pointsOk curvePos fast false false runsPos = true := by
  refine pointsOk_chunks 5 35 (by decide +kernel) fun i hi => ?_
  have h :  i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
    i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
    i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
    i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact posPoints0
  · exact posPoints1
  · exact posPoints2
  · exact posPoints3
  · exact posPoints4
  · exact posPoints5
  · exact posPoints6
  · exact posPoints7
  · exact posPoints8
  · exact posPoints9
  · exact posPoints10
  · exact posPoints11
  · exact posPoints12
  · exact posPoints13
  · exact posPoints14
  · exact posPoints15
  · exact posPoints16
  · exact posPoints17
  · exact posPoints18
  · exact posPoints19
  · exact posPoints20
  · exact posPoints21
  · exact posPoints22
  · exact posPoints23
  · exact posPoints24
  · exact posPoints25
  · exact posPoints26
  · exact posPoints27
  · exact posPoints28
  · exact posPoints29
  · exact posPoints30
  · exact posPoints31
  · exact posPoints32
  · exact posPoints33
  · exact posPoints34

theorem points_neg : pointsOk curveNeg fast true false runsNeg = true := by
  refine pointsOk_chunks 24 3 (by decide +kernel) fun i hi => ?_
  have h :  i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact negPoints0
  · exact negPoints1
  · exact negPoints2

theorem point_pos {x : W} (lo : 0x33000000 ≤ x.toNat) (hi : x.toNat < 0x5c000000)
    (h : x ∈ hardWords ∨ ∃ u ∈ runsPos, u.b = x.toNat % 2^31 / 2^23 ∧
      2^23 + x.toNat % 2^23 ∈ u.skip) :
    (as_if_rsqrt1pf_cr x).toNat / 2^31 = 0 ∧
      pointBetween (curvePos (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23)
        ((as_if_rsqrt1pf_cr x).toNat % 2^31) = true := by
  rw [← fast_eq (by omega) (.inl (by omega))]
  refine point_word (s := false) (by omega) ?_
  have s : ¬ 2^31 ≤ x.toNat := by omega
  rw [decide_eq_false s]
  rcases h with h | ⟨u, hu, e, mem⟩
  · have := List.all_eq_true.mp entries_ok x h
    rwa [ite_eq_right s, decide_eq_false s] at this
  · rw [← e]
    exact List.all_eq_true.mp (List.all_eq_true.mp points_pos u hu) _ mem

theorem point_neg {x : W} (s : 2^31 ≤ x.toNat) (lo : 0x33000000 ≤ x.toNat % 2^31)
    (hi : x.toNat % 2^31 < 0x3f800000)
    (h : x ∈ hardWords ∨ ∃ u ∈ runsNeg, u.b = x.toNat % 2^31 / 2^23 ∧
      2^23 + x.toNat % 2^23 ∈ u.skip) :
    (as_if_rsqrt1pf_cr x).toNat / 2^31 = 0 ∧
      pointBetween (curveNeg (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23)
        ((as_if_rsqrt1pf_cr x).toNat % 2^31) = true := by
  rw [← fast_eq lo (.inr hi)]
  refine point_word (s := false) (by omega) ?_
  rw [decide_eq_true s]
  rcases h with h | ⟨u, hu, e, mem⟩
  · have := List.all_eq_true.mp entries_ok x h
    rwa [ite_eq_left s, decide_eq_true s] at this
  · rw [← e]
    exact List.all_eq_true.mp (List.all_eq_true.mp points_neg u hu) _ mem

end AsIf.Rsqrt1p
