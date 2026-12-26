import AsIf.Optimizations.HeadMinimax

/-!
What if only the number m of rivals is used to state a guarantee?
Every m is realized with p = 0 on a cube. Thus the fixed-box lower
bound specializes to a matching obstruction for the simpler policy.
-/

namespace AsIf.Head.Box.Index.Cube

def lo : Scores := fun _ => 0
def hi : Scores := fun _ => 2

theorem low_in (m : Nat) : Inside lo hi lo (m+1) := by
  intro i _
  unfold lo hi
  decide

theorem low_top (m : Nat) : Top lo (m+1) 0 := by
  refine ⟨by omega, fun i _ => ?_⟩
  unfold Leads wins lo
  omega

def others (m : Nat) := rivals lo hi (m+1) 0

theorem others_length (m : Nat) : (others m).length = m := by
  unfold others rivals
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    simp [lo, hi, wins]

theorem count_eq (m : Nat) : count lo hi (m+1) = m := by
  rw [count, (best_top lo (by omega : 0 < m+1)).unique (low_top m)]
  exact others_length m

theorem split (m : Nat) : splitCounts lo hi (m+1) = (0,m) := by
  have none : above hi (m+1) 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i mem
    have := mem_rivals.mp mem
    unfold hi wins at this
    omega
  rw [splitCounts, (best_top lo (by omega : 0 < m+1)).unique (low_top m)]
  simp [none, count_eq]

end AsIf.Head.Box.Index.Cube

namespace AsIf.Head.Box.Index

/-- Worst box with m rivals. A policy may depend on the entire box,
but it has to choose its distribution before observing any scores. -/
def Attainable (m a b : Nat) : Prop :=
  ∀ (n : Nat) (l u : Scores), 0 < n → count l u n = m →
    Feasible l u n b (fun k => a*k)

/-- A relative guarantee 1 + a/b is possible for every box with m
positive rivals exactly at or above 1 + excess(m)/(weight(m)+2). -/
theorem minimax {m a b : Nat} (pos : 0 < m) (den : 0 < b) :
    Attainable m a b ↔ b * excess m ≤ a * (weight m + 2) := by
  constructor
  · intro guarantee
    have hn : 0 < m+1 := by omega
    have lower := (ratio (a := a) (Cube.low_in m) hn (Cube.split m) den).mp
      (guarantee _ _ _ hn (Cube.count_eq m))
    simpa [denominator, weight, delta, Nat.ne_of_gt pos, Nat.mul_comm] using lower
  · intro target n l u hn size
    refine ⟨policy l u n, policy_sound l u hn, by rw [policy_mass]; omega, ?_⟩
    intro s seen w hs hw cert
    have bound := upper hs hw cert
    dsimp only at bound
    rw [policy_mass, size] at bound ⊢
    apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
    rw [Nat.add_mul, Nat.mul_add b, Nat.mul_add (weight m + 2), Nat.mul_left_comm b,
      Nat.mul_left_comm (weight m + 2) a, ← Nat.mul_assoc b, ← Nat.mul_assoc a]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ target) _

/-- With no rival the optimal cost is exactly zero. -/
theorem free {l u : Scores} {n : Nat} (empty : count l u n = 0) (s : Scores) :
    work s (policy l u n) = 0 := by
  have nil := List.length_eq_zero_iff.mp empty
  simp [policy, nil, work, Tree.cost, Tree.run]

end AsIf.Head.Box.Index
