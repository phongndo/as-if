import AsIf.Semantics.ThresholdTree
import AsIf.Semantics.Boundary

/-!
Precompute one row per actual change of answer and one final answer.
At run time, search once for the first row whose key is at least lo.
Its key either covers hi or witnesses the first ambiguity. No expression
evaluation or floating-point operation occurs in the lookup.
-/

namespace AsIf.Filter

open Observation

structure Table where
  rows : List (Nat × Bool)
  last : Nat × Bool
  deriving Repr

def keys (f : Filter) (last : Nat) : List Nat :=
  (f.boundaries.filter fun k => decide (k < last)).mergeSort

def prepare (f : Filter) (last : Nat) : Table where
  rows := (f.keys last).map fun k => (k, f.atRank k)
  last := (last, f.atRank last)

private def lookup (lo : Nat) (tail : Nat × Bool) : List (Nat × Bool) → Nat × Bool
  | [] => tail
  | row :: rest => if lo ≤ row.1 then row else lookup lo tail rest

def Table.resolve (t : Table) (lo hi : Nat) : Except Nat Bool :=
  let (k, b) := lookup lo t.last t.rows
  if k < hi then .error k else .ok b

private def chain (last : Bool) : List (Nat × Bool) → Filter
  | [] => .lit last
  | (k, b) :: rest => .branch (.le k) (.lit b) (chain last rest)

/-- A threshold program with exactly one test for each nonterminal row. -/
def Table.toFilter (t : Table) : Filter := chain t.last.2 t.rows

private theorem chain_edges (last : Bool) (xs : List (Nat × Bool)) :
    (chain last xs).edges = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [chain, edges, ih]

theorem Table.size (t : Table) : t.toFilter.edges.length = t.rows.length := by
  simp [toFilter, chain_edges]

private theorem chain_atRank (i : Nat) (tail : Nat × Bool) (xs : List (Nat × Bool)) :
    (chain tail.2 xs).atRank i = (lookup i tail xs).2 := by
  unfold atRank
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases le : i ≤ x.1 <;> simp [chain, eval, le, lookup, ih]

variable {last k lo hi : Nat} {f g : Filter}

theorem mem_keys : k ∈ f.keys last ↔ k ∈ f.boundaries ∧ k < last := by
  simp [keys]

/-- No equivalent threshold expression on [0,last] has fewer
comparisons than the number of nonterminal rows in this table. -/
theorem minimum (eq : ∀ i ≤ last, f.atRank i = g.atRank i) :
    (f.prepare last).rows.length ≤ g.edges.length := by
  have nd : (f.keys last).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (((ThresholdTree.distinct f.edges).filter _).filter _)
  simp only [prepare, List.length_map]
  apply nd.length_le_of_subset
  intro i mem
  obtain ⟨change, lt⟩ := mem_keys.mp mem
  exact necessary eq lt change

private theorem ordered (f : Filter) (last : Nat) : (f.keys last).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega)
    (f.boundaries.filter fun k => decide (k < last))
  exact h.imp fun h => of_decide_eq_true h

private theorem first (f : Filter) (valid : lo ≤ last) {xs : List Nat}
    (order : xs.Pairwise (· ≤ ·)) :
    let row := lookup lo (last, f.atRank last) (xs.map fun i => (i, f.atRank i))
    lo ≤ row.1 ∧ (row.1 = last ∨ row.1 ∈ xs) ∧ row.2 = f.atRank row.1 ∧
      ∀ i ∈ xs, lo ≤ i → row.1 ≤ i := by
  induction xs with
  | nil => simp [lookup, valid]
  | cons i tail ih =>
    obtain ⟨head, sorted⟩ := List.pairwise_cons.mp order
    simp only [List.map_cons, lookup, List.mem_cons]
    split
    · rename_i le
      exact ⟨le, .inr (.inl rfl), rfl, fun j mem _ =>
        mem.elim (fun e => Nat.le_of_eq e.symm) (head j)⟩
    · rename_i lt
      obtain ⟨low, member, same, least⟩ := ih sorted
      refine ⟨low, member.imp_right Or.inr, same, ?_⟩
      rintro j (rfl | mem) limit
      · contradiction
      · exact least j mem limit

private theorem locate (f : Filter) (valid : lo ≤ last) :
    let row := lookup lo (f.prepare last).last (f.prepare last).rows
    lo ≤ row.1 ∧ row.1 ≤ last ∧
      (row.1 < last → f.atRank row.1 ≠ f.atRank (row.1+1)) ∧
      ∀ i, lo ≤ i → i ≤ row.1 → f.atRank i = row.2 := by
  obtain ⟨low, member, same, least⟩ := first f valid (ordered f last)
  dsimp only [prepare]
  have bounds := member.imp_right mem_keys.mp
  refine ⟨low, bounds.elim Nat.le_of_eq (fun h => Nat.le_of_lt h.2), ?_, ?_⟩
  · intro h
    exact (mem_boundaries _ _).mp (bounds.resolve_left (Nat.ne_of_lt h)).1
  · intro i left right
    rw [same]
    have stable (j : Nat) (l : lo ≤ j) (u : j <
        (lookup lo (f.prepare last).last (f.prepare last).rows).1) :
        f.atRank j = f.atRank (j+1) := by
      apply Classical.byContradiction
      intro diff
      have endLe := bounds.elim Nat.le_of_eq (fun h => Nat.le_of_lt h.2)
      exact Nat.not_lt_of_ge (least j (mem_keys.mpr
        ⟨(mem_boundaries _ _).mpr diff, Nat.lt_of_lt_of_le u endLe⟩) l) u
    exact ThresholdTree.flat right (fun j l => stable j (Nat.le_trans left l))

/-- The lower bound in `minimum` is attained on the entire ordered domain.
The program is a size witness. It need not have minimum evaluation depth. -/
theorem toFilter_atRank (f : Filter) {i : Nat} (valid : i ≤ last) :
    (f.prepare last).toFilter.atRank i = f.atRank i := by
  obtain ⟨low, _, _, flat⟩ := locate f valid
  rw [Table.toFilter, chain_atRank]
  exact (flat i (Nat.le_refl _) low).symm

/-- A refusal returns two adjacent, conflicting ranks. -/
theorem refusal (valid : lo ≤ hi) (limit : hi ≤ last)
    (e : (f.prepare last).resolve lo hi = .error k) :
    lo ≤ k ∧ k < hi ∧ f.atRank k ≠ f.atRank (k+1) := by
  obtain ⟨l, _, diff, _⟩ := locate f (Nat.le_trans valid limit)
  unfold Table.resolve at e
  dsimp only at e
  split at e
  · rename_i lt
    cases e
    exact ⟨l, lt, diff (Nat.lt_of_lt_of_le lt limit)⟩
  · contradiction

/-- No earlier adjacent pair in the interval disagrees. -/
theorem first_refusal (valid : lo ≤ hi) (limit : hi ≤ last)
    (e : (f.prepare last).resolve lo hi = .error k) :
    ∀ j, lo ≤ j → j < k → f.atRank j = f.atRank (j+1) := by
  obtain ⟨_, _, _, flat⟩ := locate f (Nat.le_trans valid limit)
  unfold Table.resolve at e
  dsimp only at e
  split at e
  · cases e
    intro j left right
    exact (flat j left (Nat.le_of_lt right)).trans (flat (j+1) (by omega) right).symm
  · contradiction

/-- The decision uses all and only the information in the interval. -/
theorem resolve_exact (f : Filter) (valid : lo ≤ hi) (limit : hi ≤ last) :
    Exact (fun i => lo ≤ i ∧ i ≤ hi) f.atRank
      ((f.prepare last).resolve lo hi).toOption := by
  intro b
  cases e : (f.prepare last).resolve lo hi with
  | error k =>
    obtain ⟨left, right, ne⟩ := refusal valid limit e
    have no := collision (possible := fun i => lo ≤ i ∧ i ≤ hi)
      (x := k) (y := k+1) ⟨left, by omega⟩ ⟨by omega, right⟩ ne
    exact iff_of_false (by simp [Except.toOption]) (fun h => no ⟨b, h⟩)
  | ok a =>
    obtain ⟨_, _, _, flat⟩ := locate f (Nat.le_trans valid limit)
    have forced : Forces (fun i => lo ≤ i ∧ i ≤ hi) f.atRank a := by
      unfold Table.resolve at e
      dsimp only at e
      split at e
      · contradiction
      · rename_i ge
        cases e
        exact fun i h => flat i h.1 (Nat.le_trans h.2 (Nat.le_of_not_lt ge))
    simp only [Except.toOption, Option.some.injEq]
    exact ⟨fun eq i h => (forced i h).trans eq, fun h =>
      (forced lo ⟨Nat.le_refl _, valid⟩).symm.trans (h lo ⟨Nat.le_refl _, valid⟩)⟩

end AsIf.Filter
