import AsIf.Optimizations.SoftmaxPrefix

/-!
Real prefixes with the same rounded subtotal. The fillers have weights
zero, one half and three quarters. Every prefix logit is strictly negative.
The first exact maximum will be the first word of the common suffix.
-/

namespace AsIf.SoftmaxArgmax.Prefix

open MathCore EFT.Lane

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

abbrev Below (xs : List W) :=
  ∀ x ∈ xs, x.toNat % F.sign < F.inf ∧ val x < val (0 : W)

abbrev Witness (m : Nat) (d : W) (xs : List W) :=
  xs.length = m ∧ Below xs ∧ serial xs 0 = d

private abbrev near : W := 0xb3800000
private abbrev tight : W := 0xb3000000
private abbrev half : W := 0xbf317218
private abbrev threeQ : W := 0xbe934b11
private abbrev skip : W := 0xc3000000

/-- The complete family at length two, ordered by the transmitted label. -/
def pairExample : Nat → List W
  | 0 => [tight, half]
  | 1 => [threeQ, threeQ]
  | 2 => [half, tight]
  | 3 => [near, half]
  | _ => [half, near]

/-- The complete family at length three. -/
def tripleExample : Nat → List W
  | 0 => [tight, half, half]
  | 1 => [near, tight, skip]
  | 2 => [half, tight, half]
  | 3 => [near, skip, tight]
  | 4 => [skip, near, tight]
  | 5 => [half, half, tight]
  | 6 => [near, half, half]
  | 7 => [half, near, half]
  | 8 => [half, half, near]
  | _ => [threeQ, threeQ, half]

-- A Boolean check keeps reduction of the finite cases independent of
-- proofs of list membership. Its specification still concerns the actual
-- serial exponential and every word in the prefix.
private def testRow (m : Nat) (d : W) (xs : List W) :=
  xs.length == m &&
  xs.all (fun x => decide (x.toNat % F.sign < F.inf ∧ val x < val (0 : W))) &&
  serial xs 0 == d

private theorem checked {m d xs} (h : testRow m d xs) : Witness m d xs := by
  simp only [testRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pair_examples : ∀ i : Fin 5, Witness 2 0x3fc00000 (pairExample i.val) ∧
    label 2 (candidates (pairExample i.val) 0) = i.val := by
  have all : ∀ i : Fin 5, testRow 2 0x3fc00000 (pairExample i.val) = true ∧
      label 2 (candidates (pairExample i.val) 0) = i.val := by decide +kernel
  exact fun i => ⟨checked (all i).1, (all i).2⟩

theorem triple_examples : ∀ i : Fin 10, Witness 3 0x40000000 (tripleExample i.val) ∧
    slot (candidates (tripleExample i.val) 0) = i.val := by
  have all : ∀ i : Fin 10, testRow 3 0x40000000 (tripleExample i.val) = true ∧
      slot (candidates (tripleExample i.val) 0) = i.val := by decide +kernel
  exact fun i => ⟨checked (all i).1, (all i).2⟩

variable {m i j : Nat} {xs : List W}

private theorem pad : Below [skip] ∧ weight 0 skip = 0 ∧
    ¬ gap skip 0 ≤ cutoff 0 ∧ ¬ gap skip 0 ≤ cutoff 1 := by
  simp only [Below, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel

private theorem front (h : Witness m 0x40000000 xs) (c : candidates xs 0 = (i,j)) :
    Witness (m+1) 0x40000000 (skip :: xs) ∧
    candidates (skip :: xs) 0 = (i+1,j+1) := by
  obtain ⟨len, valid, sum⟩ := h
  obtain ⟨valid0, weight0, no0, no1⟩ := pad
  refine ⟨⟨by simp [len], ?_, ?_⟩, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨valid0 _ (by simp), valid⟩
  · simp only [serial, List.map_cons, List.foldl_cons, weight0, show fadd 0 0 = 0 by decide +kernel]
    exact sum
  · have l := congrArg Prod.fst c
    have r := congrArg Prod.snd c
    simp only [candidates, search] at l r
    simp only [candidates, search, List.findIdx_cons, decide_eq_true_eq, no0, no1,
      ↓reduceIte, l, r]

private theorem back (h : Witness m 0x40000000 xs) (c : candidates xs 0 = (0,j))
    (pos : 0 < m) :
    Witness (m+1) 0x40000000 (xs ++ [skip]) ∧
    candidates (xs ++ [skip]) 0 = (0, if j < m then j else m+1) := by
  obtain ⟨len, valid, sum⟩ := h
  refine ⟨⟨by simp [len], ?_, ?_⟩, ?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (valid a) (pad.1 a)
  · rw [serial_append, sum, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      pad.2.1]
    decide +kernel
  · rw [candidates_append, c, len, show candidates [skip] 0 = (1,1) by decide +kernel]
    simp [merge, continueAt, pos, Nat.add_comm]

/-- Insert one zero-weight logit between two distinct hits. -/
private theorem middle (law : AntitoneExp) (h : Witness m 0x40000000 xs)
    (c : candidates xs 0 = (0,j)) (pos : 0 < j) :
    ∃ ys, Witness (m+1) 0x40000000 ys ∧ candidates ys 0 = (0,j+1) := by
  cases xs with
  | nil =>
    have := congrArg Prod.snd c
    change 0 = j at this
    omega
  | cons x xs =>
    obtain ⟨len, valid, sum⟩ := h
    obtain ⟨valid0, weight0, no0, no1⟩ := pad
    obtain ⟨hx, rest⟩ := List.forall_mem_cons.mp valid
    refine ⟨x :: skip :: xs, ⟨by simp at len; simp [len], ?_, ?_⟩, ?_⟩
    · exact List.forall_mem_cons.mpr
        ⟨hx, List.forall_mem_cons.mpr ⟨valid0 _ (by simp), rest⟩⟩
    · have w : (weight 0 x).toNat ≤ one.toNat :=
        (exp_cuts law (nonpositive_sub hx.1 (by unfold finite; decide) (Int.le_of_lt hx.2))).1
      have b := (add_bounds (by decide : (0 : W).toNat ≤ cap) w).2.2
      simp only [serial, List.map_cons, List.foldl_cons, weight0, (add_zero b).2]
      exact sum
    · simp only [candidates, search, List.findIdx_cons, decide_eq_true_eq, Prod.mk.injEq] at c ⊢
      obtain ⟨left, right⟩ := c
      simp only [no0, no1, ↓reduceIte]
      constructor
      · split at left <;> split <;> omega
      · split at right <;> split <;> omega

/-- Every ordered pair is reachable with subtotal two, even with a
strictly larger peak still to come. -/
theorem realize (law : AntitoneExp) (large : 3 ≤ m) (le : i ≤ j) (bound : j ≤ m) :
    ∃ xs, Witness m 0x40000000 xs ∧ candidates xs 0 = (i,j) := by
  induction large generalizing i j with
  | refl =>
    have size : slot (i,j) < 10 := slot_bound (m := 3) (v := (i,j)) ⟨le, bound⟩
    obtain ⟨w, same⟩ := triple_examples ⟨_, size⟩
    exact ⟨_, w, slot_injective (candidates_bound _ _).1 le same⟩
  | @step m large ih =>
    have enough : 3 ≤ m := large
    cases i with
    | succ i =>
      obtain ⟨xs, w, c⟩ := ih (i := i) (j := j-1) (by omega) (by omega)
      have h := front w c
      rw [show j-1+1 = j by omega] at h
      exact ⟨_, h⟩
    | zero =>
      by_cases last : j = m
      · obtain ⟨xs, w, c⟩ := ih (i := 0) (j := j-1) (by omega) (by omega)
        have h := middle law w c (by omega)
        rwa [show j-1+1 = j by omega] at h
      · obtain ⟨xs, w, c⟩ := ih (i := 0) (j := min j m) (by omega) (by omega)
        have h := back w c (by omega)
        rw [show (if min j m < m then min j m else m+1) = j by split <;> omega] at h
        exact ⟨_, h⟩

end AsIf.SoftmaxArgmax.Prefix
