import AsIf.Optimizations.HeadResumeWeights

/-!
An exact rigidity criterion for deterministic probe policies. If an
everywhere competitive mixture must start each positive-weight tree
with the same query, conditioning on its reply preserves the comparison
on the whole residual box. After a fixed leader, equality in the cost
bound also forces the same multiset of probes.
-/

namespace AsIf.Head.Box.Index.Resume

variable {l u s : Scores} {n h i k : Nat} {ps : Mixture} {d : Tree}

/-- A single ex ante distribution competes on every possible input. -/
def NoCostlier (l u : Scores) (n : Nat) (ps : Mixture) (d : Tree) : Prop :=
  ∀ s, Inside l u s n → work s ps ≤ mass ps * d.cost s

/-- Every sound mixture that matches or improves the cost everywhere
must reproduce the same multiset of probes in each supported tree.
The order need not agree once the remaining certificate is forced. -/
def Rigid (l u : Scores) (n : Nat) (d : Tree) : Prop :=
  ∀ ps, OnSupport ps (fun t => t.IndexSound l u n) → NoCostlier l u n ps d →
    ∀ s, Inside l u s n → OnSupport ps (fun t => (d.run s).2.Perm (t.run s).2)

theorem Rigid.equal_work (rigid : Rigid l u n d) (ok : Sound l u n ps)
    (bound : NoCostlier l u n ps d) (hs : Inside l u s n) :
    work s ps = mass ps * d.cost s := by
  have same := rigid ps (fun _ _ mem _ => ok _ mem) bound s hs
  rw [← total.cost, ← total.constant]
  exact total.congr fun x t mem pos => (same x t mem pos).length_eq.symm

namespace Rigid

/-- If every component costs at least k and the mean costs at most k,
each positive-weight component has to attain the bound. -/
theorem tight (lower : OnSupport ps (fun t => k ≤ t.cost s))
    (upper : work s ps ≤ mass ps * k) : OnSupport ps (fun t => t.cost s ≤ k) := by
  apply (total.lower (ps := ps) (f := fun _ => k) (g := fun t => t.cost s) lower).2
  rwa [total.cost, total.constant]

/-- Distinct mandatory probes fill the entire available trace. -/
theorem packed {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (bound : ys.length ≤ xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    simp [this]
  | cons i rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨hit, more⟩ := List.cons_subset.mp sub
    have split := List.perm_cons_erase hit
    refine (List.Perm.cons i (ih distinct ?_ ?_)).trans split.symm
    · intro j hj
      have ne : j ≠ i := by rintro rfl; exact fresh hj
      exact (List.mem_erase_of_ne ne).mpr (more hj)
    · rw [split.length_eq] at bound
      exact Nat.le_of_succ_le_succ bound

theorem fixed (hh : Top l n h) (known : l h = u h) : Rigid l u n (search n l u n) := by
  intro qs ok bound a ha
  have hn := Nat.zero_lt_of_lt hh.1
  have hw := best_top a hn
  have closed := fixed_search ha hw hh known
  have upper := tight (ps := qs) (s := a) (k := (search n l u n).cost a)
    (fun x t mem pos =>
      fixed_leader ha hw hh known (Tree.index_certificate (ok x t mem pos) ha hw))
    (bound a ha)
  intro x t mem pos
  exact packed (optimal ha hn (search_sound l u hn)).1
    (closed.2 _ (Tree.index_certificate (ok x t mem pos) ha hw)) (upper x t mem pos)

theorem leaf (j : Nat) (v : Int) : Rigid l u n (.leaf j v) := by
  intro qs _ bound a ha
  have upper := tight (ps := qs) (s := a) (k := 0) (fun _ _ _ _ => Nat.zero_le _) (bound a ha)
  intro x t mem pos
  exact packed (by simp [Tree.run]) (List.nil_subset _) (upper x t mem pos)

def Starts (i : Nat) (t : Tree) := ∃ next, t = .probe i next

private def tail (a : Int) : Tree → Tree
  | .probe _ next => next a
  | .leaf j v => .leaf j v

def descend (a : Int) (ps : Mixture) : Mixture :=
  ps.map fun e => (e.1, tail a e.2)

theorem mass_descend (a : Int) (ps : Mixture) : mass (descend a ps) = mass ps := by
  induction ps with
  | nil => rfl
  | cons head rest ih => exact congrArg (head.1 + ·) ih

theorem expense (starts : OnSupport ps (Starts i)) (s : Scores) :
    work s ps = work s (descend (s i) ps) + mass ps := by
  induction ps with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x,t⟩ := head
    have later := ih (fun _ _ mem => starts _ _ (List.mem_cons_of_mem _ mem))
    change x * t.cost s + work s rest =
      x * (tail (s i) t).cost s + work s (descend (s i) rest) + (x + mass rest)
    by_cases pos : 0 < x
    · obtain ⟨next, rfl⟩ := starts x t (List.mem_cons_self ..) pos
      rw [Tree.cost_probe, tail, Nat.mul_add, Nat.mul_one]
      omega
    · simp [Nat.eq_zero_of_not_pos pos, later]

theorem supported (starts : OnSupport ps (Starts i))
    (ok : OnSupport ps (fun t => t.IndexSound l u n)) (hs : Inside l u s n) (hi : i < n) :
    OnSupport (descend (s i) ps)
      (fun t => t.IndexSound (put l i (s i)) (put u i (s i)) n) := by
  intro x t mem pos
  obtain ⟨⟨y,p⟩, hp, eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨sub, rfl⟩ := starts y p hp pos
  exact branch (ok _ _ hp pos) hs hi

/-- A forced common first probe incurs one unit of work in every
component. On each possible reply the same weights still apply. -/
theorem probe {next : Int → Tree} (hi : i < n)
    (force : ∀ qs, OnSupport qs (fun t => t.IndexSound l u n) →
      NoCostlier l u n qs (.probe i next) → OnSupport qs (Starts i))
    (follow : ∀ s, Inside l u s n →
      Rigid (put l i (s i)) (put u i (s i)) n (next (s i))) :
    Rigid l u n (.probe i next) := by
  intro qs ok bound a ha
  have starts := force qs ok bound
  have fits : NoCostlier (put l i (a i)) (put u i (a i)) n (descend (a i) qs)
      (next (a i)) := by
    intro b hb
    obtain ⟨old, same⟩ := original ha hi hb
    have before := bound b old
    rw [expense starts b, Tree.cost_probe, same, Nat.mul_add, Nat.mul_one] at before
    rw [mass_descend]
    exact Nat.le_of_add_le_add_right before
  have same := follow a ha _ (supported starts ok ha hi) fits a (after_probe ha i)
  intro x t mem pos
  obtain ⟨sub, rfl⟩ := starts x t mem pos
  apply List.Perm.cons i
  exact same x (sub (a i)) (List.mem_map.mpr ⟨_, mem, rfl⟩) pos

end Rigid
end AsIf.Head.Box.Index.Resume
