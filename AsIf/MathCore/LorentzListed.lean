import AsIf.MathCore.LorentzPoints1
import AsIf.MathCore.LorentzPoints2

/-! All inputs of `as_if_lorentz_gammaf_cr` that are checked directly. -/

namespace AsIf.Lorentz
open Alg MathCore

set_option maxRecDepth 8000

theorem points_pos : pointsOk curve fast false false runs = true := by
  refine pointsOk_chunks 10 6 (by decide +kernel) fun i hi => ?_
  have h :  i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact points0
  · exact points1
  · exact points2
  · exact points3
  · exact points4
  · exact points5

theorem points_neg : pointsOk curve fast true false runs = true := by
  refine pointsOk_chunks 10 6 (by decide +kernel) fun i hi => ?_
  have h :  i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact negPoints0
  · exact negPoints1
  · exact negPoints2
  · exact negPoints3
  · exact negPoints4
  · exact negPoints5

theorem point_word' {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (h : x ∈ hardWords ∨ ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧
      2^23 + x.toNat % 2^23 ∈ u.skip) :
    (as_if_lorentz_gammaf_cr x).toNat / 2^31 = 0 ∧
      pointBetween (curve (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23)
        ((as_if_lorentz_gammaf_cr x).toNat % 2^31) = true := by
  rw [← fast_eq lo hi]
  refine point_word (s := false) (by omega) ?_
  rcases h with h | ⟨u, hu, e, mem⟩
  · exact List.all_eq_true.mp entries_ok x h
  · rw [← e]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s]
      exact List.all_eq_true.mp (List.all_eq_true.mp points_neg u hu) _ mem
    · rw [decide_eq_false s]
      exact List.all_eq_true.mp (List.all_eq_true.mp points_pos u hu) _ mem

end AsIf.Lorentz
