import AsIf.Semantics.ThresholdHull

/-!
Rigidity at minimum static size. Required boundaries occur in order as
a subsequence of *any* correct tree's inorder tests. At equality there
is no room for a repeated, irrelevant or unreachable comparison.
-/

namespace AsIf.ThresholdTree

variable {α : Type} {i last : Nat} {f : Nat → α} {xs : List Nat}

private theorem split_ordered (order : xs.Pairwise (· < ·)) (k : Nat) :
    ∃ a b : List Nat, (∀ i ∈ a, i < k) ∧ (∀ i ∈ b, k < i) ∧
      (xs = a ++ b ∨ xs = a ++ k :: b) := by
  induction xs with
  | nil => exact ⟨[], [], by simp, by simp, .inl rfl⟩
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    rcases Nat.lt_trichotomy x k with lt | rfl | gt
    · obtain ⟨a, b, before, after, parts⟩ := ih rest
      refine ⟨x :: a, b, List.forall_mem_cons.mpr ⟨lt, before⟩, after, ?_⟩
      exact parts.imp (congrArg (List.cons x)) (congrArg (List.cons x))
    · exact ⟨[], xs, by simp, first, .inr rfl⟩
    · exact ⟨[], x :: xs, by simp,
        List.forall_mem_cons.mpr ⟨gt, fun i hi => Nat.lt_trans gt (first i hi)⟩, .inl rfl⟩

/-- Both ranks straddling a required boundary strictly below the root
enter the left child. Above the root both enter the right child. -/
private theorem necessary (t : ThresholdTree α) (order : xs.Pairwise (· < ·))
    (required : ∀ i ∈ xs, run i t ≠ run (i+1) t) : xs.Sublist t.tests := by
  induction t generalizing xs with
  | leaf =>
    cases xs with
    | nil => exact .slnil
    | cons i tail => exact False.elim (required i (by simp) rfl)
  | branch k l r left right =>
    obtain ⟨a, b, before, after, parts⟩ := split_ordered order k
    have al : a.Sublist xs := by
      rcases parts with rfl | rfl <;> exact List.sublist_append_left ..
    have bl : b.Sublist xs := by
      rcases parts with rfl | rfl
      · exact List.sublist_append_right ..
      · exact List.sublist_append_of_sublist_right (List.sublist_cons_self ..)
    have ls : a.Sublist l.tests := by
      apply left (order.sublist al)
      intro i mem
      have le := before i mem
      simpa only [run, ite_eq_left (Nat.le_of_lt le), ite_eq_left (show i+1 ≤ k from le)]
        using required i (al.subset mem)
    have rs : b.Sublist r.tests := by
      apply right (order.sublist bl)
      intro i mem
      have gt := after i mem
      simpa only [run, ite_eq_right (Nat.not_le.mpr gt), ite_eq_right (show ¬ i+1 ≤ k by omega)]
        using required i (bl.subset mem)
    rw [tests]
    rcases parts with rfl | rfl
    · exact ls.append (rs.cons k)
    · exact ls.append (rs.cons_cons k)

/-- A fixed input at either side of a boundary actually takes the
corresponding branch. This holds even for a tree with redundant tests. -/
theorem reaches (t : ThresholdTree α) (diff : run i t ≠ run (i+1) t) :
    (i, true) ∈ path i t ∧ (i, false) ∈ path (i+1) t := by
  induction t with
  | leaf => exact False.elim (diff rfl)
  | branch k l r left right =>
    rcases Nat.lt_trichotomy i k with lt | rfl | gt
    · have le : i+1 ≤ k := lt
      simp only [run, path, ite_eq_left (Nat.le_of_lt lt), ite_eq_left le] at diff ⊢
      exact ⟨List.mem_cons_of_mem _ (left diff).1, List.mem_cons_of_mem _ (left diff).2⟩
    · simp [path, show ¬ i+1 ≤ i by omega]
    · have no : ¬ i+1 ≤ k := by omega
      simp only [run, path, ite_eq_right (Nat.not_le.mpr gt), ite_eq_right no] at diff ⊢
      exact ⟨List.mem_cons_of_mem _ (right diff).1, List.mem_cons_of_mem _ (right diff).2⟩

variable [DecidableEq α]

theorem tests_sublist (t : ThresholdTree α) (complete : Covers f last xs)
    (same : ∀ i ≤ last, run i t = f i) :
    (compile f last xs).tests.Sublist t.tests := by
  apply necessary t (compile_ordered ..)
  intro i mem
  rw [compile, balanced_tests] at mem
  obtain ⟨lt, change⟩ := (mem_changes complete).mp mem
  rw [same i (by omega), same _ lt]
  exact change

/-- All correct trees of minimum static size have the very same list
of tests. The tree shape, hence the paths and depth, can still vary. -/
theorem minimum_shape (t : ThresholdTree α) (complete : Covers f last xs)
    (same : ∀ i ≤ last, run i t = f i)
    (tight : t.tests.length ≤ (compile f last xs).tests.length) :
    t.tests = (compile f last xs).tests ∧ t.tests.Pairwise (· < ·) ∧
      ∀ i ∈ t.tests, i < last ∧ (i, true) ∈ path i t ∧ (i, false) ∈ path (i+1) t := by
  have eq := (tests_sublist t complete same).eq_of_length_le tight
  refine ⟨eq.symm, eq ▸ compile_ordered f last xs, ?_⟩
  intro i mem
  rw [← eq, compile, balanced_tests] at mem
  obtain ⟨lt, change⟩ := (mem_changes complete).mp mem
  exact ⟨lt, reaches t (by rw [same _ (by omega), same _ lt]; exact change)⟩

theorem minimum_outcome {P : Nat → Prop} {lo hi : Nat} {a : α}
    (t : ThresholdTree α) (complete : Covers f last xs)
    (same : ∀ i ≤ last, run i t = f i)
    (tight : t.tests.length ≤ (compile f last xs).tests.length)
    (e : Extremes P lo hi) (valid : hi ≤ last) :
    Outcome P t a ↔ Outcome P (compile f last xs) a :=
  (ordered_outcome e valid same (minimum_shape t complete same tight).2.1).trans
    (compile_outcome complete e valid).symm

/-! Two failure cases separate a sparse set of legal ranks from its
hull and minimum depth from minimum static size. -/

open Observation

/-- The missing middle has its own answer. Even though the two allowed
ranks agree, every correct tree can return the missing answer. -/
theorem missing_middle :
    let P := fun i : Nat => i = 0 ∨ i = 2
    let f := fun i : Nat => decide (i = 1)
    ¬ ∃ t : ThresholdTree Bool, (∀ i ≤ 2, run i t = f i) ∧ Refines (Outcome P t) id P f := by
  intro P f
  have e : Extremes P 0 2 := by
    refine ⟨.inl rfl, .inr rfl, ?_⟩
    rintro _ (rfl | rfl) <;> unfold interval <;> decide
  rw [exists_refining_iff e (Nat.le_refl _)]
  intro safe
  obtain ⟨x, allowed, eq⟩ := safe 1 ⟨by decide, by decide⟩
  rcases allowed with rfl | rfl <;> contradiction

/-- On ranks 0..3 the answers are 0,1,1,2. This depth-optimal tree
uses no repeated thresholds. Choosing 0 at the root and 2 at its left
child reaches the otherwise dead leaf labelled 3. -/
theorem depth_alone :
    let f := fun i : Nat => if i ≤ 0 then 0 else if i ≤ 2 then 1 else 2
    let t : ThresholdTree Nat :=
      .branch 0 (.branch 1 (.leaf 0) (.leaf 3)) (.branch 2 (.leaf 1) (.leaf 2))
    (∀ i ≤ 3, run i t = f i) ∧ t.tests.Nodup ∧
    (∀ u : ThresholdTree Nat, (∀ i ≤ 3, run i u = f i) → t.depth ≤ u.depth) ∧
    ¬ Refines (Outcome (interval 0 3) t) id (interval 0 3) f := by
  intro f t
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro i _
    by_cases h : i ≤ 0
    · simp only [t, run, f, ite_eq_left h, ite_eq_left (show i ≤ 1 by omega)]
    · simp only [t, run, f, ite_eq_right h]
  · intro u same
    have cover : Covers f 3 (List.range 3) := fun _ h _ => List.mem_range.mpr h
    have sub : [0, 2] ⊆ changes f 3 (List.range 3) := by
      intro i mem
      rw [mem_changes cover]
      simp at mem
      rcases mem with rfl | rfl <;> decide
    have size : 2 ≤ (changes f 3 (List.range 3)).length :=
      (show [0, 2].Nodup by decide).length_le_of_subset sub
    have h := (minimum u cover same).2
    rw [compile, balanced_depth, height_le] at h
    change 2 ≤ u.depth
    apply Nat.le_of_not_gt
    intro low
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show u.depth ≤ 1 by omega)
    omega
  · intro safe
    have wrong : Outcome (interval 0 3) t 3 :=
      ⟨_, .left (i := 0) ⟨by decide, by decide⟩ (by decide)
        (.right (i := 2) ⟨by decide, by decide⟩ (by decide) (.leaf 3))⟩
    obtain ⟨x, _, eq⟩ := safe 3 wrong
    change (3 : Nat) = (if x ≤ 0 then 0 else if x ≤ 2 then 1 else 2) at eq
    split at eq <;> first | contradiction | split at eq <;> contradiction

end AsIf.ThresholdTree
