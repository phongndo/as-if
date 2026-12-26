import AsIf.Semantics.DecisionTable

/-!
Compile a whole family of closed-interval decisions into a single
threshold tree on the interval parameter. Each endpoint must move
monotonically, but it may jump or stall. The answer inside the window
can be nonmonotone. The three possible outputs are true, false and
refusal. In particular, two nearby refusal regions can merge.
-/

namespace AsIf.Filter

variable {domain last i : Nat} {lo hi : Nat → Nat}

structure Window (domain last : Nat) (lo hi : Nat → Nat) : Prop where
  valid : ∀ i, i ≤ last → lo i ≤ hi i
  bound : ∀ i, i ≤ last → hi i ≤ domain
  lower : ∀ i j, i ≤ j → j ≤ last → lo i ≤ lo j
  upper : ∀ i j, i ≤ j → j ≤ last → hi i ≤ hi j

def Table.window (table : Table) (lo hi : Nat → Nat) (i : Nat) : Option Bool :=
  (table.resolve (lo i) (hi i)).toOption

/-- At most two candidate thresholds per change of the point answer. -/
def candidates (f : Filter) (domain last : Nat) (lo hi : Nat → Nat) :=
  let ks := f.keys domain
  ks.map (fun k => firstAbove last lo k - 1) ++
    ks.map (fun k => firstAbove last hi k - 1)

def windowTree (f : Filter) (domain last : Nat) (lo hi : Nat → Nat) :=
  ThresholdTree.compile ((f.prepare domain).window lo hi) last (f.candidates domain last lo hi)

private theorem unchanged (f : Filter) (step : i < last)
    {op : Nat → Nat} (mono : ∀ i j, i ≤ j → j ≤ last → op i ≤ op j)
    (endLe : op (i+1) ≤ domain)
    (absent : i ∉ (f.keys domain).map (fun k => firstAbove last op k - 1)) :
    ∀ k, op i ≤ k → k < op (i+1) → f.atRank k = f.atRank (k+1) := by
  intro k start stop
  apply Classical.byContradiction
  intro diff
  have lt := (firstAbove_iff mono (show i ≤ last by omega) k).mpr start
  have ge := mt (firstAbove_iff mono step k).mp (Nat.not_le.mpr stop)
  apply absent
  apply List.mem_map.mpr
  exact ⟨k, mem_keys.mpr ⟨(mem_boundaries f k).mpr diff, by omega⟩, by omega⟩

/-- A new point can destroy a previously unanimous answer only on
the right. A previous conflict can disappear only on the left. -/
theorem Window.covers (w : Window domain last lo hi) (f : Filter) :
    ThresholdTree.Covers ((f.prepare domain).window lo hi) last
      (f.candidates domain last lo hi) := by
  intro i step change
  apply Classical.byContradiction
  intro missing
  apply change
  have later := w.valid _ step
  have earlier := w.valid i (by omega)
  have l := w.lower i _ (by omega) step
  have h := w.upper i _ (by omega) step
  have limit := w.bound _ step
  simp only [candidates, List.mem_append, not_or] at missing
  have left := unchanged f step w.lower (Nat.le_trans later limit) missing.1
  have right := unchanged f step w.upper limit missing.2
  have same (b : Bool) :
      (f.prepare domain).window lo hi i = some b ↔
        (f.prepare domain).window lo hi (i+1) = some b := by
    rw [Table.window, Table.window,
      resolve_exact f earlier (w.bound i (by omega)) b, resolve_exact f later limit b]
    constructor
    · intro old j hj
      by_cases covered : j ≤ hi i
      · exact old j ⟨by omega, covered⟩
      have eq : f.atRank (hi i) = f.atRank j :=
        ThresholdTree.flat (by omega) (fun k a b => right k a (Nat.lt_of_lt_of_le b hj.2))
      exact eq.symm.trans (old _ ⟨earlier, Nat.le_refl _⟩)
    · intro new j hj
      by_cases covered : lo (i+1) ≤ j
      · exact new j ⟨covered, by omega⟩
      have eq : f.atRank j = f.atRank (lo (i+1)) :=
        ThresholdTree.flat (by omega) (fun k a b => left k (Nat.le_trans hj.1 a) b)
      exact eq.trans (new _ ⟨Nat.le_refl _, later⟩)
  cases e : (f.prepare domain).window lo hi i with
  | some b => exact ((same b).mp e).symm
  | none =>
    cases ne : (f.prepare domain).window lo hi (i+1) with
    | none => rfl
    | some b => rw [(same b).mpr ne] at e; contradiction

theorem Window.correct (w : Window domain last lo hi) (f : Filter) (ok : i ≤ last) :
    ThresholdTree.run i (windowTree f domain last lo hi) =
      (f.prepare domain).window lo hi i :=
  ThresholdTree.correct (w.covers f) ok

theorem Window.minimum (w : Window domain last lo hi) (f : Filter)
    (t : ThresholdTree (Option Bool))
    (same : ∀ i ≤ last, ThresholdTree.run i t = (f.prepare domain).window lo hi i) :
    let tree := windowTree f domain last lo hi
    tree.tests.length ≤ t.tests.length ∧ tree.depth ≤ t.depth :=
  ThresholdTree.minimum t (w.covers f) same

theorem windowTree_bound (f : Filter) (domain last : Nat) (lo hi : Nat → Nat) :
    (windowTree f domain last lo hi).tests.length ≤ 2 * (f.prepare domain).rows.length := by
  exact Nat.le_trans (ThresholdTree.size_bound ..)
    (by simp [candidates, prepare, Nat.two_mul])

end AsIf.Filter
