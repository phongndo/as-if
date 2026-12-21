/-!
Top-k selection by insertion, with ties broken by the lower index. The order is
strict and total on distinct indices. `moeTopK_perm` shows that the scan order
does not matter when equal indices mean equal entries. There is no theorem here
about `moeMerge`, about the length or sortedness of the result, or about a
kernel.
-/

namespace AsIf.MoETopK

/-- A score and an index. -/
structure Expert where
  score : Int
  idx   : Nat
  deriving DecidableEq, Repr

/-- Higher score first, then lower index. -/
def moeBetter (a b : Expert) : Bool :=
  decide (b.score < a.score ∨ (a.score = b.score ∧ a.idx < b.idx))

/-- Insert into a sorted list and keep `k` entries. -/
def moeInsert (k : Nat) (e : Expert) : List Expert → List Expert
  | [] => if k = 0 then [] else [e]
  | x :: xs =>
    if k = 0 then []
    else if moeBetter e x then
      (e :: x :: xs).take k
    else
      x :: moeInsert (k - 1) e xs

/-- Insert the entries one at a time. -/
def moeTopK (k : Nat) (es : List Expert) : List Expert :=
  es.foldl (fun acc e => moeInsert k e acc) []

/-- Insert the entries of one selection into the other. -/
def moeMerge (k : Nat) (a b : List Expert) : List Expert :=
  b.foldl (fun acc e => moeInsert k e acc) a

theorem moeBetter_irrefl (a : Expert) : moeBetter a a = false := by
  unfold moeBetter; simp

theorem moeBetter_asymm {a b : Expert} (h : moeBetter a b = true) : moeBetter b a = false := by
  unfold moeBetter at *; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *; omega

theorem moeBetter_trans {a b c : Expert}
    (hab : moeBetter a b = true) (hbc : moeBetter b c = true) : moeBetter a c = true := by
  unfold moeBetter at *; simp only [decide_eq_true_eq] at *; omega

theorem moeBetter_total {a b : Expert} (hne : a.idx ≠ b.idx) :
    moeBetter a b = true ∨ moeBetter b a = true := by
  unfold moeBetter; simp only [decide_eq_true_eq]; omega

/-- Inserting and then keeping `m ≤ k` entries equals keeping and then inserting. -/
theorem moeInsert_take (m k : Nat) (hm : m ≤ k) (e : Expert) (xs : List Expert) :
    (moeInsert k e xs).take m = moeInsert m e (xs.take m) := by
  induction m generalizing k xs with
  | zero => simp [moeInsert]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases xs with
      | nil => simp [moeInsert]
      | cons x xt =>
        simp only [moeInsert, Nat.succ_ne_zero, ite_false, List.take_succ_cons, Nat.add_sub_cancel]
        by_cases h : moeBetter e x = true
        · simp only [h, ite_true]
          cases m with
          | zero => simp
          | succ m' =>
            simp only [List.take_succ_cons, List.take_take]
            rw [Nat.min_eq_left (Nat.le_of_succ_le_succ hm), List.take_succ_cons,
                Nat.min_eq_left (Nat.le_succ m')]
        · have hf : moeBetter e x = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ite_false, List.take_succ_cons]
          rw [ih k (by omega) xt]

/-- Two entries with distinct indices can be inserted in either order. -/
theorem moeInsert_comm (k : Nat) (a b : Expert) (hne : a.idx ≠ b.idx) (xs : List Expert) :
    moeInsert k a (moeInsert k b xs) = moeInsert k b (moeInsert k a xs) := by
  induction k generalizing xs with
  | zero =>
    cases xs <;> simp [moeInsert]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [moeInsert, Nat.succ_ne_zero, ite_false]
      rcases moeBetter_total hne with hab | hba
      · have hba' := moeBetter_asymm hab
        simp only [hab, hba', ite_true, Bool.false_eq_true, ite_false, List.take_succ_cons]
        cases k <;> simp
      · have hab' := moeBetter_asymm hba
        simp only [hab', hba, ite_true, Bool.false_eq_true, ite_false, List.take_succ_cons]
        cases k <;> simp
    | cons x xt =>
      simp only [moeInsert, Nat.succ_ne_zero, ite_false]
      by_cases hax : moeBetter a x = true
      · by_cases hbx : moeBetter b x = true
        · rcases moeBetter_total hne with hab | hba
          · have hba' := moeBetter_asymm hab
            simp only [hax, hbx, ite_true, List.take_succ_cons, moeInsert, Nat.succ_ne_zero,
                       Bool.false_eq_true, ite_false, hab, hba', Nat.add_sub_cancel]
            cases k with
            | zero => simp [moeInsert]
            | succ k' =>
              simp only [moeInsert, Nat.succ_ne_zero, ite_false, hbx, ite_true, List.take_succ_cons]
          · have hab' := moeBetter_asymm hba
            simp only [hax, hbx, ite_true, List.take_succ_cons, moeInsert, Nat.succ_ne_zero,
                       Bool.false_eq_true, ite_false, hab', hba, Nat.add_sub_cancel]
            cases k with
            | zero => simp [moeInsert]
            | succ k' =>
              simp only [moeInsert, Nat.succ_ne_zero, ite_false, hax, ite_true, List.take_succ_cons]
        · have hbx' : moeBetter b x = false := Bool.eq_false_iff.mpr hbx
          have hba' : moeBetter b a = false := by
            by_cases h : moeBetter b a = true
            · exact absurd (moeBetter_trans h hax) hbx
            · exact Bool.eq_false_iff.mpr h
          simp only [hax, hbx', ite_true, Bool.false_eq_true, ite_false, List.take_succ_cons,
                     moeInsert, Nat.succ_ne_zero, hba', Nat.add_sub_cancel]
          cases k with
          | zero => simp [moeInsert]
          | succ k' =>
            simp only [moeInsert, Nat.succ_ne_zero, Bool.false_eq_true, ite_false, hbx',
                       List.take_succ_cons, Nat.add_sub_cancel]
            rw [moeInsert_take k' (k' + 1) (Nat.le_succ k') b xt]
      · have hax' : moeBetter a x = false := Bool.eq_false_iff.mpr hax
        by_cases hbx : moeBetter b x = true
        · have hab' : moeBetter a b = false := by
            by_cases h : moeBetter a b = true
            · exact absurd (moeBetter_trans h hbx) hax
            · exact Bool.eq_false_iff.mpr h
          simp only [hax', hbx, ite_true, Bool.false_eq_true, ite_false, List.take_succ_cons,
                     moeInsert, Nat.succ_ne_zero, hab', Nat.add_sub_cancel]
          cases k with
          | zero => simp [moeInsert]
          | succ k' =>
            simp only [moeInsert, Nat.succ_ne_zero, Bool.false_eq_true, ite_false, hax',
                       List.take_succ_cons, Nat.add_sub_cancel]
            rw [moeInsert_take k' (k' + 1) (Nat.le_succ k') a xt]
        · have hbx' : moeBetter b x = false := Bool.eq_false_iff.mpr hbx
          simp only [hax', hbx', Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
          simp only [moeInsert, Nat.succ_ne_zero, hax', hbx', Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
          rw [ih xt]

/-- An entry that ranks after all `k` entries of a full list is dropped. -/
theorem moeInsert_full_drop (k : Nat) (e : Expert) (xs : List Expert)
    (hlen : xs.length = k) (hdrop : ∀ x ∈ xs, moeBetter e x = false) :
    moeInsert k e xs = xs := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [moeInsert] at hlen ⊢
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xt =>
      have hx : moeBetter e x = false := hdrop x (List.mem_cons_self ..)
      simp only [moeInsert, Nat.succ_ne_zero, hx, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      rw [ih xt (by simpa using hlen) (fun y hy => hdrop y (List.mem_cons_of_mem _ hy))]

/-- With equal scores, a scan that replaces the best only on `>` returns the first
entry it meets, so reversing the scan changes the answer. `moeTopK` returns
index 0 both ways. -/
theorem moe_tie_order_flip_counterexample :
    let e0 : Expert := ⟨10, 0⟩
    let e1 : Expert := ⟨10, 1⟩
    let naiveTop1 := fun (es : List Expert) =>
      es.foldl (fun best e => if e.score > best.score then e else best) ⟨-1000, 999⟩
    naiveTop1 [e0, e1] ≠ naiveTop1 [e1, e0] ∧
    moeTopK 1 [e0, e1] = moeTopK 1 [e1, e0] ∧
    moeTopK 1 [e0, e1] = [e0] := by
  decide

/-- The first two entries can be swapped. -/
theorem moeTopK_swap_pair (k : Nat) (a b : Expert) (hne : a.idx ≠ b.idx) (rest : List Expert) :
    moeTopK k (a :: b :: rest) = moeTopK k (b :: a :: rest) := by
  unfold moeTopK
  simp only [List.foldl_cons]
  rw [moeInsert_comm k b a (Ne.symm hne) []]

/-- Every order of the same entries gives the same selection, if entries with
equal indices are equal. -/
theorem moeTopK_perm (k : Nat) {xs ys : List Expert} (h : xs.Perm ys)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, a.idx = b.idx → a = b) :
    moeTopK k xs = moeTopK k ys := by
  unfold moeTopK
  refine h.foldl_eq' (fun a ha b hb acc => ?_) []
  by_cases hab : a.idx = b.idx
  · rw [unique a ha b hb hab]
  · exact moeInsert_comm k b a (Ne.symm hab) acc

end AsIf.MoETopK
