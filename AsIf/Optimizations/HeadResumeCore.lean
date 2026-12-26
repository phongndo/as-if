import AsIf.Optimizations.HeadPeel

/-!
Improve an arbitrary correct index tree while it runs. Each observed row
becomes a singleton in the residual box. Once the lower leader is fixed,
the ordinary score search asks only rows that every index certificate
must contain. It is then safe to replace the entire remaining tree.

The guarantee concerns probes on each input. Updating bounds, comparing
endpoints and choosing a branch are free in this model.
-/

namespace AsIf.Head.Box.Index.Resume

variable {l u s : Scores} {n h i w : Nat} {p t : Tree}

/-- Once the best lower endpoint is exact, score search has the shortest
index certificate length. Every row it reads belongs to every certificate. -/
theorem fixed_search (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (fixed : l h = u h) :
    (search n l u n).cost s = (shortest l u s n w).length ∧
      ∀ seen, IndexCertificate l u s n seen w → ((search n l u n).run s).2 ⊆ seen := by
  have hn := Nat.zero_lt_of_lt hw.1
  have ok : (search n l u n).IndexSound l u n := fun a ha => (search_sound l u hn a ha).1
  obtain ⟨cert, least⟩ := shortest_spec hs hw
  constructor
  · exact Nat.le_antisymm (fixed_leader hs hw hh fixed cert)
      (least _ (Tree.index_certificate ok hs hw))
  intro seen good j asked
  rcases List.mem_cons.mp ((index_bound hs hw good).1 asked) with rfl | mem
  · apply Classical.byContradiction
    intro miss
    obtain ⟨rfl, _, _⟩ := omitted hs hw hh good miss
    exact (Int.ne_of_lt ((trace_iff hs hw _).mp asked).2.1) fixed
  · exact mem

private def restart (n : Nat) (l u : Scores) (fallback : Tree) :=
  let k := best l n
  if l k = u k then search n l u n
  else if Dominates u n k (l k) then Tree.leaf k 0
  else fallback

/-- Specialize to the residual box on each branch. A repeated probe can
use the known value for free. An out-of-range probe has no interval, so
leave its entire suffix intact. Only the index of a leaf is observable. -/
def tree (n : Nat) (l u : Scores) : Tree → Tree
  | .leaf j a => restart n l u (.leaf j a)
  | .probe i next =>
    restart n l u <|
      if i < n then
        let follow := fun a => tree n (put l i a) (put u i a) (next a)
        if l i = u i then follow (l i) else .probe i follow
      else .probe i next

theorem leaf (hh : Top l n h) (openTop : l h ≠ u h) :
    tree n l u (.leaf h 0) = .leaf h 0 := by
  have key := (best_top l (Nat.zero_lt_of_lt hh.1)).unique hh
  simp only [tree, restart, key, ite_eq_right openTop, ite_self]

/-- A fixed lower leader makes the remaining index search optimal. -/
theorem fixed (hh : Top l n h) (eq : l h = u h) (p : Tree) :
    tree n l u p = search n l u n := by
  have key := (best_top l (Nat.zero_lt_of_lt hh.1)).unique hh
  cases p <;> simp only [tree, restart, key, ite_eq_left eq]

/-- A row that beats the lower leader immediately fixes a new leader.
All previous interval collapses are retained in l and u. -/
theorem strong (hh : Top l n h) (hi : i < n) {a : Int} (ahead : wins a i (l h) h)
    (p : Tree) :
    tree n (put l i a) (put u i a) p = search n (put l i a) (put u i a) n :=
  fixed (new_leader hh hi ahead) (by simp [put]) p

/-- A variable leader with no possible rival needs no final probe. -/
theorem stop (hh : Top l n h) (openTop : l h ≠ u h) (safe : Dominates u n h (l h))
    (p : Tree) : tree n l u p = .leaf h 0 := by
  have key := (best_top l (Nat.zero_lt_of_lt hh.1)).unique hh
  cases p <;> simp only [tree, restart, key, ite_eq_right openTop, ite_eq_left safe]

/-- A contested leader leaves the next uncertain probe intact. This
includes probing the leader itself in the score component. -/
theorem query (hh : Top l n h) (openTop : l h ≠ u h)
    (contested : ¬ Dominates u n h (l h)) (hi : i < n) (variableRow : l i ≠ u i)
    (next : Int → Tree) :
    tree n l u (.probe i next) =
      .probe i (fun a => tree n (put l i a) (put u i a) (next a)) := by
  have key := (best_top l (Nat.zero_lt_of_lt hh.1)).unique hh
  simp only [tree, restart, key, ite_eq_right openTop, ite_eq_right contested,
    ite_eq_left hi, ite_eq_right variableRow]

theorem probe (hh : Top l n h) (openTop : l h ≠ u h) (mem : i ∈ rivals l u n h)
    (next : Int → Tree) :
    tree n l u (.probe i next) =
      .probe i (fun a => tree n (put l i a) (put u i a) (next a)) := by
  obtain ⟨hi, ne, possible⟩ := mem_rivals.mp mem
  have variableRow : l i ≠ u i := by
    intro eq
    exact hh.2 i hi (by rwa [eq])
  exact query hh openTop (fun d => d i hi ne possible) hi variableRow next

/-- Inclusion concerns the set of rows. Their order can change. We count
queries separately because the original tree can probe a row repeatedly. -/
structure Improves (n : Nat) (s : Scores) (old fresh : Tree) : Prop where
  answer : Top s n (fresh.run s).1.1
  probes : (fresh.run s).2 ⊆ (old.run s).2
  cost : fresh.cost s ≤ old.cost s

private theorem unchanged (ok : p.IndexSound l u n) (hs : Inside l u s n) :
    Improves n s p p :=
  ⟨ok s hs, List.Subset.refl _, Nat.le_refl _⟩

private theorem restart_spec (ok : p.IndexSound l u n) (hs : Inside l u s n)
    (fallback : Improves n s p t) : Improves n s p (restart n l u t) := by
  have hn := Nat.zero_lt_of_lt (ok s hs).1
  have hh := best_top l hn
  have hw := best_top s hn
  unfold restart
  dsimp only
  split
  · rename_i eq
    have cert := Tree.index_certificate ok hs hw
    have opt := fixed_search hs hw hh eq
    exact ⟨(search_sound l u hn s hs).1, opt.2 _ cert, fixed_leader hs hw hh eq cert⟩
  split
  · rename_i done
    exact ⟨done.top hh.1 (hs _ hh.1).1 (fun j hj => (hs j hj).2),
      List.nil_subset _, Nat.zero_le _⟩
  exact fallback

/-- A realization of the residual box is an original input with the
specified reply. The queried row must have an interval. -/
theorem original (hs : Inside l u s n) (hi : i < n) {a : Scores}
    (ha : Inside (put l i (s i)) (put u i (s i)) a n) :
    Inside l u a n ∧ a i = s i := by
  have same : a i = s i := by
    have seen := ha i hi
    simp [put] at seen
    omega
  refine ⟨?_, same⟩
  intro j hj
  by_cases e : i = j
  · subst j
    rw [same]
    exact hs i hi
  · simpa [put, e] using ha j hj

/-- Correctness of the continuation on the whole residual box. -/
theorem branch {next : Int → Tree} (ok : (Tree.probe i next).IndexSound l u n)
    (hs : Inside l u s n) (hi : i < n) :
    (next (s i)).IndexSound (put l i (s i)) (put u i (s i)) n := by
  intro a ha
  obtain ⟨old, same⟩ := original hs hi ha
  simpa only [Tree.run, same] using ok a old

/-- Pointwise domination for every index-sound tree, including trees
that repeat a probe or query rows outside the specified box. -/
theorem improves (ok : p.IndexSound l u n) (hs : Inside l u s n) :
    Improves n s p (tree n l u p) := by
  induction p generalizing l u with
  | leaf j a =>
    rw [tree]
    exact restart_spec ok hs (unchanged ok hs)
  | probe i next ih =>
    rw [tree]
    apply restart_spec ok hs
    by_cases hi : i < n
    · rw [ite_eq_left hi]
      have better := ih (s i) (branch ok hs hi) (after_probe hs i)
      dsimp only
      split
      · rename_i known
        have eq : l i = s i := by have := hs i hi; omega
        rw [eq]
        refine ⟨better.answer, ?_, ?_⟩
        · intro j hj
          exact List.mem_cons_of_mem _ (better.probes hj)
        · rw [Tree.cost_probe]
          exact Nat.le.step better.cost
      · refine ⟨better.answer, ?_, ?_⟩
        · simp only [Tree.run]
          exact List.cons_subset.mpr ⟨List.mem_cons_self ..,
            fun _ hj => List.mem_cons_of_mem _ (better.probes hj)⟩
        · rw [Tree.cost_probe, Tree.cost_probe]
          exact Nat.add_le_add_right better.cost 1
    · rw [ite_eq_right hi]
      exact unchanged ok hs

theorem sound (ok : p.IndexSound l u n) : (tree n l u p).IndexSound l u n :=
  fun _ hs => (improves ok hs).answer

theorem cost_le (ok : p.IndexSound l u n) (hs : Inside l u s n) :
    (tree n l u p).cost s ≤ p.cost s :=
  (improves ok hs).cost

end AsIf.Head.Box.Index.Resume
