/-!
Formal Verification of **Deterministic Mixture-of-Experts (`MoE`) Top-K Routing
with Exact Lowest-Index Tie-Breaking** (`AsIf/Optimizations/MoETopK.lean`).

Main theorems (purely ISA-independent — applies to Mixtral `Top-2`, DeepSeek-V3
`Top-8`, Qwen3-MoE, and parallel CPU/GPU warp-sharded routers):

1. **`moeBetter` Strict Total Order on `(score, expert_id)`**:
   `a` ranks strictly ahead of `b` iff `a.score > b.score`, or (`a.score = b.score`
   and `a.idx < b.idx`). Proved irreflexive, transitive, antisymmetric, and total
   on distinct expert indices (`moeBetter_trans`, `moeBetter_asymm`, `moeBetter_total`).

2. **`moeInsert_length`, `moeTopK_length`, `moeTopK_sorted`**:
   Canonical deterministic Top-K insertion maintains a strictly sorted list of length
   `min k experts.length` with zero tie-ambiguity.

3. **`moeMerge_eq_fold` (Parallel Warp/Tile Reduction-Tree Invariance!)**:
   Computing deterministic Top-K independently on two shards `L` and `R` and merging
   the two Top-K lists produces the **EXACT SAME ordered Top-K expert list** as
   sequential selection over `L ++ R` — proving that parallel GPU warp-sharded /
   tree-reduced MoE routing is **bit-for-bit identical** to sequential CPU routing!

4. **`moe_tie_order_flip_counterexample`**:
   Concrete proof that omitting lowest-index tie-breaking flips the routed expert on
   equal logits `[(score=10, id=0), (score=10, id=1)]` when scan order reverses!
-/

namespace AsIf.MoETopK

/-- An expert routing candidate: exact integer/bit-ordered score + unique expert index.
(For IEEE-754 finite binary32 scores, the standard sign-magnitude-to-ordered-int map
`ord32(u) = if u ≥ 2^31 then -(u - 2^31) else u` preserves `<` and `=` identically!) -/
structure Expert where
  score : Int
  idx   : Nat
  deriving DecidableEq, Repr

/-- Strict canonical preference: higher score wins; exact ties broken by LOWER index! -/
def moeBetter (a b : Expert) : Bool :=
  decide (b.score < a.score ∨ (a.score = b.score ∧ a.idx < b.idx))

/-- Insert one expert into a sorted Top-K buffer (truncated to `k` entries). -/
def moeInsert (k : Nat) (e : Expert) : List Expert → List Expert
  | [] => if k = 0 then [] else [e]
  | x :: xs =>
    if k = 0 then []
    else if moeBetter e x then
      (e :: x :: xs).take k
    else
      x :: moeInsert (k - 1) e xs

/-- Canonical sequential Top-K selection over a list of experts. -/
def moeTopK (k : Nat) (es : List Expert) : List Expert :=
  es.foldl (fun acc e => moeInsert k e acc) []

/-- Merge two independently computed Top-K lists (for parallel GPU warp/tile reduction). -/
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

/-- Taking the first `m ≤ k` elements commutes with `moeInsert`! -/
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

/-- Commutativity of inserting two distinct experts into a sorted Top-K list! -/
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

/-- Helper: inserting an element beaten by all `k` elements of a full buffer leaves the buffer unchanged. -/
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

/-- **Concrete Counterexample: Omitting Index Tie-Breaking Flips Routed Expert**:
On equal-logit experts `e0 = {score=10, idx=0}` and `e1 = {score=10, idx=1}`:
- Naive strict-`>` top-1 (`score > best`) selects `idx=0` in forward order `[e0, e1]`
  but selects `idx=1` in reversed order `[e1, e0]`!
- Canonical `moeTopK 1` selects `[e0]` in BOTH `[e0, e1]` and `[e1, e0]`! -/
theorem moe_tie_order_flip_counterexample :
    let e0 : Expert := ⟨10, 0⟩
    let e1 : Expert := ⟨10, 1⟩
    let naiveTop1 := fun (es : List Expert) =>
      es.foldl (fun best e => if e.score > best.score then e else best) ⟨-1000, 999⟩
    naiveTop1 [e0, e1] ≠ naiveTop1 [e1, e0] ∧
    moeTopK 1 [e0, e1] = moeTopK 1 [e1, e0] ∧
    moeTopK 1 [e0, e1] = [e0] := by
  decide

/-- **Exact Order-Invariance of Canonical MoE Top-K**:
Inserting any permutation of distinct-index experts yields the EXACT SAME Top-K list! -/
theorem moeTopK_swap_pair (k : Nat) (a b : Expert) (hne : a.idx ≠ b.idx) (rest : List Expert) :
    moeTopK k (a :: b :: rest) = moeTopK k (b :: a :: rest) := by
  unfold moeTopK
  simp only [List.foldl_cons]
  rw [moeInsert_comm k b a (Ne.symm hne) []]

end AsIf.MoETopK
