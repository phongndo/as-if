/-!
Search a non-increasing Boolean predicate for its first false index,
returning the exclusive upper bound if it is true everywhere. The cut
is allowed to fall at either endpoint. Works with empty intervals.
-/

namespace AsIf

def Initial (p : Nat → Bool) := ∀ i j, i < j → p j = true → p i = true

def bisect (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if p mid then bisect p (mid+1) hi else bisect p lo mid
  else hi
termination_by hi - lo
decreasing_by all_goals omega

theorem bisect_correct {p : Nat → Bool} (hp : Initial p) (lo hi : Nat) (valid : lo ≤ hi) :
    lo ≤ bisect p lo hi ∧ bisect p lo hi ≤ hi ∧
    ∀ i, lo ≤ i → i < hi → (i < bisect p lo hi ↔ p i = true) := by
  rw [bisect]
  split
  · let m := (lo + hi) / 2
    have hm : lo ≤ m ∧ m < hi := by unfold m; omega
    by_cases test : p m = true
    · have ⟨h₁, h₂, cut⟩ := bisect_correct hp (m+1) hi (by omega)
      simp only [show (lo+hi)/2 = m from rfl, ite_eq_left test]
      refine ⟨by omega, h₂, ?_⟩
      intro i left right
      rcases Nat.lt_trichotomy i m with lt | eq | gt
      · exact iff_of_true (by omega) (hp i m lt test)
      · exact iff_of_true (by omega) (eq.symm ▸ test)
      · exact cut i gt right
    · have ⟨h₁, h₂, cut⟩ := bisect_correct hp lo m hm.1
      simp only [show (lo+hi)/2 = m from rfl, ite_eq_right test]
      refine ⟨h₁, by omega, ?_⟩
      intro i left right
      rcases Nat.lt_trichotomy i m with lt | eq | gt
      · exact cut i left lt
      · exact iff_of_false (by omega) (eq.symm ▸ test)
      · exact iff_of_false (by omega) (fun h => test (hp m i gt h))
  · refine ⟨valid, Nat.le_refl _, ?_⟩
    intro i left right
    omega
termination_by hi - lo
decreasing_by all_goals omega

end AsIf
