import AsIf.Optimizations.Greedy
import AsIf.Float.Ordered

/-!
An ordered scalar scan replaces the current winner only on strict
improvement. A parallel reduction may keep either input on ties. Reduce
the *value*, then search the original row in index order to recover the
first occurrence. Scores are ranks; in particular the two zeros have
the same rank. NaN scores are excluded by the executable.
-/

namespace AsIf.Causal.Argmax

def scan (score : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := scan score n
    if score i < score n then n else i

def Wins (score : Nat → Nat) (n i : Nat) :=
  i < n ∧ (∀ j < i, score j < score i) ∧ ∀ j < n, score j ≤ score i

theorem winner (score : Nat → Nat) {n : Nat} (hn : 0 < n) :
    Wins score n (scan score n) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases first : n = 0
    · subst n
      simp [Wins, scan]
    obtain ⟨lt,early,all⟩ := ih (by omega)
    simp only [scan]
    split
    · rename_i better
      refine ⟨by omega, fun j hj => Nat.lt_of_le_of_lt (all j hj) better, ?_⟩
      intro j hj
      by_cases h : j = n
      · subst j; omega
      exact Nat.le_trans (all j (by omega)) (Nat.le_of_lt better)
    · rename_i lower
      refine ⟨by omega, early, ?_⟩
      intro j hj
      by_cases h : j = n
      · subst j; omega
      exact all j (by omega)

theorem unique {score : Nat → Nat} {n i j : Nat} (a : Wins score n i) (b : Wins score n j) :
    i = j := by
  have h := a.2.2 j b.1
  have k := b.2.2 i a.1
  have := a.2.1 j
  have := b.2.1 i
  omega

/-- A proposed token has to beat all earlier entries strictly. Later
entries need only fail to beat it. -/
theorem certify {score : Nat → Nat} {i n : Nat} (hi : i < n) :
    scan score n = i ↔ ∀ j < n, if j < i then score j < score i else score j ≤ score i := by
  constructor
  · intro eq j hj
    have win := winner score (show 0 < n by omega)
    rw [eq] at win
    split
    · exact win.2.1 j ‹_›
    · exact win.2.2 j hj
  · intro h
    apply unique (winner _ (by omega))
    refine ⟨hi, ?_, ?_⟩
    · intro j hj
      simpa [hj] using h j (by omega)
    · intro j hj
      specialize h j hj
      split at h <;> omega

inductive Tree where
  | leaf : Nat → Tree
  | node : Tree → Tree → Tree

namespace Tree

def includes : Tree → Nat → Prop
  | .leaf k, i => i = k
  | .node l r, i => l.includes i ∨ r.includes i

def peak (score : Nat → Nat) : Tree → Nat
  | .leaf i => score i
  | .node l r => max (l.peak score) (r.peak score)

theorem bound (score : Nat → Nat) (t : Tree) (v : Nat) :
    t.peak score ≤ v ↔ ∀ i, t.includes i → score i ≤ v := by
  induction t with
  | leaf i => simp [includes, peak]
  | node l r hl hr =>
    simp only [peak, Nat.max_le, hl, hr, includes]
    exact ⟨fun h i hi => hi.elim (h.1 i) (h.2 i),
      fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩⟩

def first (t : Tree) (score : Nat → Nat) (n : Nat) :=
  (List.range n).findIdx fun i => decide (score i = t.peak score)

/-- Arbitrary lane assignment, reduction shape and duplicate leaves.
Only the search for the first occurrence is ordered. -/
theorem first_eq (t : Tree) {n : Nat} (hn : 0 < n) (covers : ∀ i, t.includes i ↔ i < n)
    (score : Nat → Nat) : t.first score n = scan score n := by
  obtain ⟨idx,early,all⟩ := winner score hn
  have val : t.peak score = score (scan score n) := by
    apply Nat.le_antisymm
    · exact (bound ..).2 fun i h => all i ((covers i).mp h)
    · exact (bound ..).1 (Nat.le_refl _) _ ((covers _).mpr idx)
  apply (List.findIdx_eq (by simpa using idx)).mpr
  simp only [List.getElem_range, val, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨True.intro, fun i hi => Nat.ne_of_lt (early i hi)⟩

end Tree

def ranks (f : Format) (row : Nat → Nat) (i : Nat) := Ordered.word f (row i)

theorem same_zero (f : Format) :
    Ordered.word f (f.pack false 0) = Ordered.word f (f.pack true 0) := by
  simp [Ordered.word_pack, Ordered.signed]

/-- Changing the selection algorithm as well as the evaluation schedule
preserves every row and the full cache. Rank zero would place NaNs below
ordered entries; the native comparison is used only on finite rows. -/
theorem greedy {X K : Type} (m : Model X (Nat → Nat)) (f : Format) (tree : Tree)
    {n : Nat} (hn : 0 < n) (covers : ∀ i, tree.includes i ↔ i < n)
    (stop : Nat → Bool) (draft : List Nat → List Nat) (limit : Nat) (history : List Nat)
    (net : Network X K) (prev : Nat → Nat) :
    m.speculate ⟨fun r => tree.first (ranks f r) n, stop⟩ draft limit limit history net prev =
      m.serial ⟨fun r => scan (ranks f r) n, stop⟩ limit net prev := by
  simp only [Tree.first_eq tree hn covers]
  exact m.greedy _ _ _ _ (Nat.le_refl _) _ _ _

end AsIf.Causal.Argmax
