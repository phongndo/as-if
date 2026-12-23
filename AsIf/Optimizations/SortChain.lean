/-!
A chain of stable sorts, the least significant key first, is the stable sort by
all keys. `mergeSort` stands for any stable sort, because there is only one
result (`StableSort.unique`). Used by the patches in `benchmarks/xla_sorts`.

Scope: lists of distinct items, here positions, and keys whose order `le` is
transitive and total. NaN and -0 are covered only through `le`: the caller must
show that its comparator is such an order. Not covered: the C++ of XLA, the
Python of JAX, a radix sort, and how a comparator is read.
-/

namespace AsIf.Optimizations.SortChain

open List

variable {α : Type _}

/-- `le` first, ties by `le'`. -/
def lex (le le' : α → α → Bool) (a b : α) : Bool :=
  le a b && (!le b a || le' a b)

structure Preorder (le : α → α → Bool) : Prop where
  trans : ∀ a b c, le a b → le b c → le a c
  total : ∀ a b, le a b || le b a

theorem Preorder.lex {le le' : α → α → Bool} (h : Preorder le) (h' : Preorder le') :
    Preorder (lex le le') where
  trans a b c := by
    have t1 := h.trans a b c
    have t2 := h.trans b c a
    have t3 := h.trans c a b
    have t4 := h'.trans a b c
    simp only [SortChain.lex]
    revert t1 t2 t3 t4
    cases le a b <;> cases le b a <;> cases le b c <;> cases le c b <;> cases le a c <;>
      cases le c a <;> cases le' a b <;> cases le' b c <;> cases le' a c <;> simp
  total a b := by
    have t1 := h.total a b; have t2 := h'.total a b
    simp only [SortChain.lex]
    revert t1 t2
    cases le a b <;> cases le b a <;> cases le' a b <;> cases le' b a <;> simp

/-- `s` is `l`, sorted by `le`, with ties in the order of `l`. -/
structure StableSort (le : α → α → Bool) (l s : List α) : Prop where
  perm : s ~ l
  pairwise : s.Pairwise fun a b => le a b ∧ (le b a → [a, b] <+ l)

theorem not_both_orders {l : List α} (nd : l.Nodup) {a b : α} (h : [a, b] <+ l)
    (h' : [b, a] <+ l) : False := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    have ⟨hx, ndt⟩ := nodup_cons.1 nd
    cases h with
    | cons _ h1 =>
      cases h' with
      | cons _ h2 => exact ih ndt h1 h2
      | cons_cons _ _ => exact hx (h1.subset (by simp))
    | cons_cons _ h1 =>
      cases h' with
      | cons _ h2 => exact hx (h2.subset (by simp))
      | cons_cons _ _ => exact hx (h1.subset (by simp))

/-- There is only one stable sort. -/
theorem StableSort.unique {le : α → α → Bool} {l s s' : List α} (nd : l.Nodup)
    (h : StableSort le l s) (h' : StableSort le l s') : s = s' := by
  refine Perm.eq_of_pairwise ?_ h.pairwise h'.pairwise (h.perm.trans h'.perm.symm)
  intro a b _ _ hab hba
  exact (not_both_orders nd (hab.2 hba.1) (hba.2 hab.1)).elim

theorem pair_sublist_of_mem {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    [a, b] <+ l ∨ [b, a] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rcases mem_cons.1 ha with rfl | ha' <;> rcases mem_cons.1 hb with rfl | hb'
    · exact (ne rfl).elim
    · exact .inl ((singleton_sublist.2 hb').cons_cons _)
    · exact .inr ((singleton_sublist.2 ha').cons_cons _)
    · exact (ih ha' hb').imp (·.cons _) (·.cons _)

theorem pairwise_of_pairs {R : α → α → Prop} :
    ∀ {l : List α}, (∀ a b, [a, b] <+ l → R a b) → l.Pairwise R
  | [], _ => .nil
  | x :: _, h =>
    .cons (fun b hb => h x b ((singleton_sublist.2 hb).cons_cons _))
      (pairwise_of_pairs fun a b s => h a b (s.cons _))

/-- Core's merge sort is a stable sort. -/
theorem stableSort_mergeSort {le : α → α → Bool} (h : Preorder le) {l : List α} (nd : l.Nodup) :
    StableSort le l (l.mergeSort le) where
  perm := mergeSort_perm l le
  pairwise := by
    have nds : (l.mergeSort le).Nodup := (mergeSort_perm l le).nodup_iff.2 nd
    refine pairwise_of_pairs fun a b s => ?_
    have hab : le a b := by
      have := (pairwise_mergeSort h.trans h.total l).sublist s
      simpa using this
    refine ⟨hab, fun hba => ?_⟩
    have ne : a ≠ b := by have := nds.sublist s; simp at this; exact this
    have ha : a ∈ l := mem_mergeSort.1 (s.subset (by simp))
    have hb : b ∈ l := mem_mergeSort.1 (s.subset (by simp))
    rcases pair_sublist_of_mem ha hb ne with h1 | h1
    · exact h1
    · exact (not_both_orders nds s (pair_sublist_mergeSort h.trans h.total hba h1)).elim

/-- Any two stable sorts, the less significant key first, make the stable sort by both keys. -/
theorem StableSort.chain {le le' : α → α → Bool} {l s t : List α} (h : StableSort le' l s)
    (h' : StableSort le s t) : StableSort (lex le le') l t where
  perm := h'.perm.trans h.perm
  pairwise := h'.pairwise.imp_of_mem fun {a b} _ _ hab => by
    have second : le b a → le' a b ∧ (le' b a → [a, b] <+ l) := fun hba => by
      have := h.pairwise.sublist (hab.2 hba)
      simpa using this
    constructor
    · cases hba : le b a <;> simp [lex, hab.1, hba]
      exact (second hba).1
    · intro hl
      simp only [lex, Bool.and_eq_true] at hl
      refine (second hl.1).2 ?_
      simpa [hab.1] using hl.2

/-- All keys, most significant first. -/
def lexAll : List (α → α → Bool) → α → α → Bool
  | [] => fun _ _ => true
  | le :: les => lex le (lexAll les)

theorem preorder_lexAll :
    ∀ {les : List (α → α → Bool)}, (∀ le ∈ les, Preorder le) → Preorder (lexAll les)
  | [], _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | _ :: _, h => (h _ (by simp)).lex (preorder_lexAll fun le m => h le (by simp [m]))

/-- One stable sort for each key, from the last key to the first, is one stable sort by all keys. -/
theorem chain_eq_lexsort (les : List (α → α → Bool)) (h : ∀ le ∈ les, Preorder le) {l : List α}
    (nd : l.Nodup) :
    les.foldr (fun le s => s.mergeSort le) l = l.mergeSort (lexAll les) := by
  induction les with
  | nil => simp [lexAll, mergeSort_of_pairwise, pairwise_of_pairs]
  | cons le les ih =>
    have hs := preorder_lexAll fun le' m => h le' (mem_cons_of_mem le m)
    have h0 := h le (by simp)
    rw [foldr_cons, ih fun le' m => h le' (by simp [m])]
    have s1 := stableSort_mergeSort hs nd
    have s2 := stableSort_mergeSort h0 (s1.perm.nodup_iff.2 nd)
    exact (s1.chain s2).unique nd (stableSort_mergeSort (h0.lex hs) nd)

/-- An order that compares a word of each item. For JAX's floats the word has -0 = +0, and
every NaN is equal and last. -/
theorem preorder_key (w : α → Nat) : Preorder fun a b => decide (w a ≤ w b) where
  trans a b c := by simpa using Nat.le_trans
  total a b := by simpa using Nat.le_total (w a) (w b)

/-- `lexsort`: positions `0 .. n-1`, keys given as words, first key most significant. -/
theorem lexsort_eq_chain (n : Nat) (keys : List (Nat → Nat)) :
    (keys.map fun w a b => decide (w a ≤ w b)).foldr (fun le s => s.mergeSort le) (range n)
      = (range n).mergeSort (lexAll (keys.map fun w a b => decide (w a ≤ w b))) :=
  chain_eq_lexsort _
    (by simp only [mem_map]; rintro _ ⟨w, _, rfl⟩; exact preorder_key w) nodup_range

/-- The less significant key must come first: the other order gives another result. -/
theorem wrong_order_differs :
    let k1 : Nat → Nat := fun i => [1, 0].getD i 0
    let k2 : Nat → Nat := fun i => [0, 1].getD i 0
    let le1 := fun a b => decide (k1 a ≤ k1 b)
    let le2 := fun a b => decide (k2 a ≤ k2 b)
    ((range 2).mergeSort le1).mergeSort le2 ≠ (range 2).mergeSort (lexAll [le1, le2]) := by
  simp [range_succ, lexAll, lex]

/-! Another dimension. An array is a function of its indices. A sort along a dimension sorts
each line on its own. -/

def transpose {n m : Type _} (x : n → m → α) : m → n → α := fun j i => x i j
def sortLast {n m : Type _} (sort : (m → α) → m → α) (x : n → m → α) : n → m → α :=
  fun i => sort (x i)
def sortFirst {n m : Type _} (sort : (n → α) → n → α) (x : n → m → α) : n → m → α :=
  fun i j => sort (fun i => x i j) i

/-- True by definition, for every sort of a line. What remains to check is that XLA means this
by a sort along a dimension. -/
theorem sortFirst_eq {n m : Type _} (sort : (n → α) → n → α) (x : n → m → α) :
    sortFirst sort x = transpose (sortLast sort (transpose x)) := rfl

end AsIf.Optimizations.SortChain
