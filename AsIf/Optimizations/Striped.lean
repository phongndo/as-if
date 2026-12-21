import Init

/-!
A concrete parallel reduction with an ordered tail. The invariant
tracks occurrences under permutations, separately for each lane.
No commutativity, associativity or identity law is assumed.
-/

namespace AsIf.Optimizations.Striped

structure Reduction (α : Type) where
  zero : α
  add : α → α → α
  valid : α → Prop
  result : List α → α → Prop
  empty : result [] zero
  leaf : ∀ {x}, valid x → result [x] x
  join : ∀ {l r a b}, result l a → result r b → result (l ++ r) (add a b)

variable {α : Type} {f : Reduction α} {a b v w xs ys : List α} {j k : Nat}

/-- Each live accumulator summarizes a disjoint part of the terms
processed so far. Indices count occurrences even for equal words. -/
private inductive Forest (f : Reduction α) : List α → List α → Prop
  | nil : Forest f [] []
  | cons {a b xs v t} (head : f.result a t) (tail : Forest f b v)
      (split : xs.Perm (a ++ b)) : Forest f xs (t :: v)

private theorem Forest.reorder (p : Forest f ys v) (eq : xs.Perm ys) : Forest f xs v := by
  cases p with
  | nil =>
    have h := eq.length_eq
    simp at h
    rw [h]
    exact .nil
  | cons head tail split => exact .cons head tail (eq.trans split)

private theorem Forest.leaves (bound : ∀ x ∈ xs, f.valid x) : Forest f xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (f.leaf (bound x (by simp))) (ih (fun t h => bound t (by simp [h]))) .rfl

private theorem Forest.start (f : Reduction α) (n : Nat) :
    Forest f [] (List.replicate n f.zero) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons f.empty ih .rfl

private theorem Forest.zip (p : Forest f xs v) (q : Forest f ys w)
    (len : v.length = w.length) :
    Forest f (xs ++ ys) (List.zipWith f.add v w) := by
  induction p generalizing w ys with
  | nil =>
    cases q with
    | nil => exact .nil
    | cons => simp at len
  | @cons a b xs v t left _ one ih =>
    cases q with
    | nil => simp at len
    | @cons c d ys w u right tail two =>
      rw [List.zipWith_cons_cons]
      refine .cons (f.join left right) (ih tail (by simpa using len)) ?_
      apply (one.append two).trans
      have mid : (b ++ c).Perm (c ++ b) := List.perm_append_comm
      simpa only [List.append_assoc] using (mid.append_right d).append_left a

private theorem Forest.split (p : Forest f xs v) (j : Nat) :
    ∃ a b, Forest f a (v.take j) ∧ Forest f b (v.drop j) ∧ xs.Perm (a ++ b) := by
  induction j generalizing xs v with
  | zero => exact ⟨[],xs,.nil,p,.rfl⟩
  | succ j ih =>
    cases p with
    | nil => exact ⟨[],[],.nil,.nil,.rfl⟩
    | @cons a b xs v t head tail sep =>
      obtain ⟨c,d,l,r,mid⟩ := ih tail
      refine ⟨a ++ c,d,.cons head l .rfl,r,?_⟩
      rw [List.append_assoc]
      exact sep.trans (mid.append_left a)

def halve (f : Reduction α) (j : Nat) (v : List α) :=
  List.zipWith f.add (v.take j) (v.drop j)

private theorem Forest.halve (p : Forest f xs v) (len : v.length = j*2) :
    Forest f xs (Striped.halve f j v) ∧ (Striped.halve f j v).length = j := by
  obtain ⟨a,b,left,right,sep⟩ := p.split j
  have l : (v.take j).length = j := by rw [List.length_take]; omega
  have r : (v.drop j).length = j := by rw [List.length_drop]; omega
  exact ⟨(left.zip right (l.trans r.symm)).reorder sep, by simp [Striped.halve,l,r]⟩

def horizontal (f : Reduction α) : Nat → List α → α
  | 0,v => v.headD f.zero
  | k+1,v => horizontal f k (halve f (2^k) v)

private theorem Forest.horizontal (p : Forest f xs v) (len : v.length = 2^k) :
    ∃ ys, xs.Perm ys ∧ f.result ys (Striped.horizontal f k v) := by
  induction k generalizing v with
  | zero =>
    cases p with
    | nil => simp at len
    | cons head tail eq =>
      cases tail with
      | nil => rw [List.append_nil] at eq; exact ⟨_,eq,head⟩
      | cons => simp at len
  | succ k ih =>
    rw [Nat.pow_succ] at len
    obtain ⟨q,hq⟩ := p.halve len
    exact ih q hq

/-- Count full stripes of width 2^k and append a short tail. -/
def run (f : Reduction α) (k : Nat) (v xs : List α) : α :=
  if 2^k ≤ xs.length then
    run f k (List.zipWith f.add v (xs.take (2^k))) (xs.drop (2^k))
  else xs.foldl f.add (horizontal f k v)
termination_by xs.length
decreasing_by
  rw [List.length_drop]
  have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

private theorem append_tail {j : α} (base : f.result xs j) (terms : ∀ x ∈ ys, f.valid x) :
    f.result (xs ++ ys) (ys.foldl f.add j) := by
  induction ys generalizing xs j with
  | nil => simpa
  | cons y ys ih =>
    have next := f.join base (f.leaf (terms y (by simp)))
    simpa using ih next (fun t h => terms t (by simp [h]))

private theorem Forest.run {xs ys v : List α} (p : Forest f xs v) (len : v.length = 2^k)
    (terms : ∀ x ∈ ys, f.valid x) :
    ∃ l, (xs ++ ys).Perm l ∧ f.result l (Striped.run f k v ys) := by
  rw [Striped.run]
  split
  · rename_i enough
    have first := Forest.leaves (f := f) (xs := ys.take (2^k))
      (fun t h => terms t (List.mem_of_mem_take h))
    have equal : v.length = (ys.take (2^k)).length := by
      rw [List.length_take, Nat.min_eq_left enough, len]
    have init := p.zip first equal
    have width : (List.zipWith f.add v (ys.take (2^k))).length = 2^k := by
      rw [List.length_zipWith, ← equal, Nat.min_self, len]
    obtain ⟨l,e,h⟩ := Forest.run init width (ys := ys.drop (2^k))
      (fun t h => terms t (List.mem_of_mem_drop h))
    rw [List.append_assoc, List.take_append_drop] at e
    exact ⟨l,e,h⟩
  · obtain ⟨l,e,h⟩ := p.horizontal len
    exact ⟨_,e.append_right ys,append_tail h terms⟩
termination_by ys.length
decreasing_by
  rw [List.length_drop]
  have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

def tree (f : Reduction α) (k : Nat) (xs : List α) :=
  run f k (List.replicate (2^k) f.zero) xs

/-- This discharges both hypotheses on the speculative sum. A dropped
term, a repeated input or a mistaken shuffle is not allowed by the model. -/
theorem tree_correct (k : Nat) (terms : ∀ x ∈ xs, f.valid x) :
    ∃ l, xs.Perm l ∧ f.result l (tree f k xs) :=
  (Forest.start f (2^k)).run (List.length_replicate ..) terms

end AsIf.Optimizations.Striped
