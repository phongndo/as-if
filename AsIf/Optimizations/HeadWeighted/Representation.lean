import AsIf.Optimizations.HeadWeighted.Lower

/-!
From one adaptive tree to one choice in a finite game. A choice is
independent of the row prices. In particular the same reduction works
against several different price lists, with no extra random draws.
-/

namespace AsIf.Head.Box.Index.Weighted.Game

inductive Action where
  | score
  | scan (order : List Nat)

def Action.legal (rows : List Nat) : Action → Prop
  | .score => True
  | .scan order => order.Perm rows

/-- Raise no row, the leader alone, or the leader and one rival. -/
inductive Test where
  | floor
  | alone
  | rival (j : Nat)

def Test.admitted (c : Prices) (h : Nat) (rows : List Nat) : Test → Prop
  | .floor => True
  | .alone => c h ≤ bill c rows
  | .rival j => j ∈ rows

def Test.input (l u : Scores) (h : Nat) : Test → Scores
  | .floor => l
  | .alone => high l u h h
  | .rival j => high l u h j

def Test.base (c : Prices) (p h : Nat) (rows : List Nat) : Test → Nat
  | .floor => p + bill c rows
  | .alone | .rival _ => p + c h

/-- Excess prices in the finite game, above the certificate of the test. -/
def extra (c : Prices) (h : Nat) (rows : List Nat) : Test → Action → Nat
  | .floor, .score => c h
  | .alone, .scan _ => bill c rows - c h
  | .rival j, .scan order => through c j order
  | _, _ => 0

variable {l u s : Scores} {n h p q i j : Nat} {t : Tree} {rows : List Nat}

private theorem through_append (c : Prices) (mem : j ∈ rows) (tail : List Nat) :
    through c j (rows ++ tail) = through c j rows := by
  induction rows with
  | nil => contradiction
  | cons i rest ih =>
    rw [List.cons_append, through, through]
    by_cases same : i = j
    · simp only [same, ↓reduceIte]
    · rw [ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))]

private theorem through_last (c : Prices) (fresh : j ∉ rows) :
    through c j (rows ++ [j]) = bill c (rows ++ [j]) := by
  induction rows with
  | nil => simp [through, bill]
  | cons i rest ih =>
    obtain ⟨ne, missing⟩ := not_or.mp (mt List.mem_cons.mpr fresh)
    rw [List.cons_append, through, bill, ite_eq_right (Ne.symm ne), ih missing]

variable (r : Ranks l u n h p q)
include r

/-- Remove the last distinct middle probe from the floor path and recurse.
On raising that label, all the earlier first visits remain compulsory on
this path, regardless of any intervening probes. -/
private theorem represent_order (ok : t.IndexSound l u n) (miss : h ∉ (t.run l).2)
    {rows : List Nat} (nd : rows.Nodup) (sub : rows ⊆ middle l u n h) :
    ∃ order, order.Perm rows ∧
      ∀ c : Prices, ∀ j ∈ rows,
        bill c (above u n h) + c h + through c j order ≤ price c (high l u h j) t := by
  by_cases live : 0 < rows.length
  · have read : rows ⊆ (t.run l).2 := fun _ mem => r.low_must ok (mem_middle.mp (sub mem)).1
    obtain ⟨j, mem, complete⟩ := last_middle miss read live u
    have next := nd.erase j
    obtain ⟨rest, perm, earlier⟩ := represent_order ok miss next
      (fun _ hx => sub (List.erase_subset hx))
    have order : (rest ++ [j]).Perm rows :=
      (List.perm_append_singleton j rest).trans ((perm.cons j).trans (List.perm_cons_erase mem).symm)
    refine ⟨_, order, ?_⟩
    intro c i hit
    by_cases same : i = j
    · subst i
      have fresh : j ∉ rest := fun seen => nd.not_mem_erase (perm.mem_iff.mp seen)
      rw [through_last c fresh, bill.perm c order]
      exact raised_cost r c ok (sub mem) sub nd complete
    · have seen := (List.mem_erase_of_ne same).mpr hit
      rw [through_append c (perm.mem_iff.mpr seen)]
      exact earlier c i seen
  · have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos live)
    subst rows
    exact ⟨[], .refl _, by simp⟩
termination_by rows.length
decreasing_by rw [List.length_erase_of_mem mem]; omega

/-- For every sound tree, one action lower-bounds the tree's price on
*every* admitted test, simultaneously for all nonnegative prices. -/
theorem represent (ok : t.IndexSound l u n) :
    ∃ a : Action, a.legal (middle l u n h) ∧
      ∀ (c : Prices) (i : Test), i.admitted c h (middle l u n h) →
        i.base c (bill c (above u n h)) h (middle l u n h) +
          extra c h (middle l u n h) i a ≤ price c (i.input l u h) t := by
  by_cases hit : h ∈ (t.run l).2
  · refine ⟨.score, trivial, ?_⟩
    intro c i valid
    cases i with
    | floor =>
      rw [Test.base, extra, Nat.add_comm]
      exact (floor_cost r c ok).2 hit
    | alone => exact leader_cost r c ok valid
    | rival j => exact raised_cost r c ok valid (List.nil_subset _) (by simp) (List.nil_subset _)
  · obtain ⟨order, perm, prices⟩ := represent_order r ok hit
      (rows := middle l u n h) ((rivals_nodup ..).filter _) (fun _ mem => mem)
    refine ⟨.scan order, perm, ?_⟩
    intro c i valid
    cases i with
    | floor => exact (floor_cost r c ok).1
    | rival j => exact prices c j valid
    | alone =>
      have unchanged : t.run l = t.run (high l u h h) := by
        apply Tree.same
        intro k mem
        have ne : k ≠ h := by rintro rfl; contradiction
        simp [high, ne]
      change c h ≤ bill c (middle l u n h) at valid
      rw [Test.base, extra, Nat.add_assoc, Nat.add_sub_of_le valid, Test.input, price, ← unchanged]
      exact (floor_cost r c ok).1

end AsIf.Head.Box.Index.Weighted.Game
