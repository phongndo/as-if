import AsIf.Optimizations.SquareMean

/-!
The reduction order in llvm/OrderedMean.cpp. Fold complete stripes
into independent lanes. Combine corresponding halves, first across
registers and then within the remaining register. Fold any tail
from the merged sum. All operations in this model are word operations.
-/

namespace AsIf.Optimizations.OrderedStripes
open Format IEEE754
open OrderDistance (Sum)

variable {f : Format} {a b v w xs ys : List Nat} {j k : Nat}

/-- Each live accumulator summarizes a disjoint part of the terms
processed so far. Indices count occurrences even for equal words. -/
private inductive Forest (f : Format) : List Nat → List Nat → Prop
  | nil : Forest f [] []
  | cons {a b xs v t} (head : Sum f a t) (tail : Forest f b v)
      (split : xs.Perm (a ++ b)) : Forest f xs (t :: v)

private theorem Forest.reorder (p : Forest f ys v) (eq : xs.Perm ys) : Forest f xs v := by
  cases p with
  | nil =>
    have h := eq.length_eq
    simp at h
    rw [h]
    exact .nil
  | cons head tail split => exact .cons head tail (eq.trans split)

private theorem Forest.leaves (bound : ∀ x ∈ xs, x ≤ f.inf) : Forest f xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (.leaf (bound x (by simp))) (ih (fun t h => bound t (by simp [h]))) .rfl

private theorem Forest.start (f : Format) (n : Nat) :
    Forest f [] (List.replicate n 0) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons .empty ih .rfl

private theorem Forest.zip (p : Forest f xs v) (q : Forest f ys w)
    (len : v.length = w.length) :
    Forest f (xs ++ ys) (List.zipWith (fadd f .rn 0) v w) := by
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
      refine .cons (.join left right) (ih tail (by simpa using len)) ?_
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

def halve (f : Format) (j : Nat) (v : List Nat) :=
  List.zipWith (fadd f .rn 0) (v.take j) (v.drop j)

private theorem Forest.halve (p : Forest f xs v) (len : v.length = j*2) :
    Forest f xs (OrderedStripes.halve f j v) ∧ (OrderedStripes.halve f j v).length = j := by
  obtain ⟨a,b,left,right,sep⟩ := p.split j
  have l : (v.take j).length = j := by rw [List.length_take]; omega
  have r : (v.drop j).length = j := by rw [List.length_drop]; omega
  exact ⟨(left.zip right (l.trans r.symm)).reorder sep, by simp [OrderedStripes.halve,l,r]⟩

def horizontal (f : Format) : Nat → List Nat → Nat
  | 0,v => v.headD 0
  | k+1,v => horizontal f k (halve f (2^k) v)

private theorem Forest.horizontal (p : Forest f xs v) (len : v.length = 2^k) :
    ∃ ys, xs.Perm ys ∧ Sum f ys (OrderedStripes.horizontal f k v) := by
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
def run (f : Format) (k : Nat) (v xs : List Nat) : Nat :=
  if 2^k ≤ xs.length then
    run f k (List.zipWith (fadd f .rn 0) v (xs.take (2^k))) (xs.drop (2^k))
  else xs.foldl (fadd f .rn 0) (horizontal f k v)
termination_by xs.length
decreasing_by
  rw [List.length_drop]
  have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

private theorem append_tail (base : Sum f xs j) (terms : ∀ x ∈ ys, x ≤ f.inf) :
    Sum f (xs ++ ys) (ys.foldl (fadd f .rn 0) j) := by
  induction ys generalizing xs j with
  | nil => simpa
  | cons y ys ih =>
    have next := base.join (.leaf (terms y (by simp)))
    simpa using ih next (fun t h => terms t (by simp [h]))

private theorem Forest.run {xs ys v : List Nat} (p : Forest f xs v) (len : v.length = 2^k)
    (terms : ∀ x ∈ ys, x ≤ f.inf) :
    ∃ l, (xs ++ ys).Perm l ∧ Sum f l (OrderedStripes.run f k v ys) := by
  rw [OrderedStripes.run]
  split
  · rename_i enough
    have first := Forest.leaves (f := f) (xs := ys.take (2^k))
      (fun t h => terms t (List.mem_of_mem_take h))
    have equal : v.length = (ys.take (2^k)).length := by
      rw [List.length_take, Nat.min_eq_left enough, len]
    have init := p.zip first equal
    have width : (List.zipWith (fadd f .rn 0) v (ys.take (2^k))).length = 2^k := by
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

def tree (f : Format) (k : Nat) (xs : List Nat) :=
  run f k (List.replicate (2^k) 0) xs

/-- This discharges both hypotheses on the speculative sum. A dropped
term, a repeated input or a mistaken shuffle is not allowed by the model. -/
theorem tree_correct (k : Nat) (terms : ∀ x ∈ xs, x ≤ f.inf) :
    ∃ l, xs.Perm l ∧ Sum f l (tree f k xs) :=
  (Forest.start f (2^k)).run (List.length_replicate ..) terms

open OrderedMean X86.ISA.FloatOps

def observe (divide : Bool) (n t : Nat) : Nat :=
  if divide then mean (count n) t else f64ToF32Mode .rn t

private theorem observe_order {n a b : Nat} (divide : Bool)
    (hn : 0 < n) (cap : n ≤ 2^53)
    (le : a ≤ b) (hb : b ≤ binary64.inf) :
    observe divide n a ≤ observe divide n b ∧ observe divide n b ≤ binary32.inf := by
  cases divide with
  | false => exact narrow_order le hb
  | true =>
    obtain ⟨pos, fin, _⟩ := count_exact hn cap
    exact ⟨mean_mono pos fin le hb, mean_bound pos fin hb⟩

/-- The two ordered nonnegative operands cannot differ only in a zero
sign. This is a comparison in the instruction model, predicate EQ_OQ. -/
theorem equal {a b : Nat} (ha : a ≤ f.inf) (hb : b ≤ f.inf) :
    fcmp f 0 a b = true ↔ a = b := by
  have wa : Ordered.word f a = f.inf + 1 + a := Ordered.word_pack f false ha
  have wb : Ordered.word f b = f.inf + 1 + b := Ordered.word_pack f false hb
  simp [fcmp,wa,wb]

def serial (xs : List Nat) := (xs.map SquareMean.term).foldl (fadd binary64 .rn 0) 0

/-- The live-out is the full speculative sum, before the original
conversion. The guard only authorizes this substitution when that
conversion (possibly preceded by division) is its only observer. -/
def version (divide : Bool) (xs : List Nat) : Nat :=
  let n := xs.length
  let d := n - 1
  let t := tree binary64 5 (xs.map SquareMean.term)
  let a := observe divide n (t-d)
  let b := observe divide n ((t+d) % 2^64)
  if (n-32 : BitVec 64).toNat ≤ 0xffffffff-32 ∧ t < binary64.inf - d ∧
      fcmp binary32 0 a b then t
  else serial xs

theorem count_gate {n : Nat} (len : n < 2^64) :
    (n-32 : BitVec 64).toNat ≤ 0xffffffff-32 ↔ 32 ≤ n ∧ n ≤ 0xffffffff := by
  rw [BitVec.toNat_sub]
  change (2^64 - 32 + n%2^64)%2^64 ≤ _ ↔ _
  rw [Nat.mod_eq_of_lt len]
  omega

/-- Value refinement of the concrete reduction order for each of the
two allowed observers. The input words may include infinities and
signed zeros. Excludes NaNs, trapping, sticky flags and observing any
intermediate. No claim about IR matching, memory or code generation. -/
theorem correct (divide : Bool) (len : xs.length < 2^64)
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf) :
    observe divide xs.length (version divide xs) = observe divide xs.length (serial xs) := by
  unfold version
  dsimp only
  split
  · rename_i guard
    obtain ⟨test,fin,eq⟩ := guard
    obtain ⟨low,high⟩ := (count_gate len).mp test
    let n := xs.length
    let t := tree binary64 5 (xs.map SquareMean.term)
    let s := serial xs
    have enough : 0 < n := by omega
    have cap : n ≤ 2^53 := by omega
    have bound : ∀ x ∈ xs.map SquareMean.term, x ≤ binary64.inf := by
      intro w h
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
      exact SquareMean.term_bound (input x mem)
    obtain ⟨l,perm,sum⟩ := tree_correct 5 bound
    obtain ⟨a,b⟩ := OrderDistance.distance (OrderDistance.serial bound) sum perm
    rw [List.length_map] at a b
    change s ≤ t + (n-1) at a
    change t ≤ s + (n-1) at b
    change t < binary64.inf - (n-1) at fin
    have upper : t + (n-1) ≤ binary64.inf := by omega
    have fit : t + (n-1) < 2^64 :=
      Nat.lt_of_le_of_lt upper (by decide +kernel)
    change fcmp binary32 0 (observe divide n (t-(n-1)))
      (observe divide n ((t+(n-1))%2^64)) = true at eq
    rw [Nat.mod_eq_of_lt fit] at eq
    have mono {p q : Nat} (le : p ≤ q) (hb : q ≤ binary64.inf) := observe_order divide enough cap le hb
    have endpoint := (equal (mono (Nat.le_refl _) (Nat.le_trans (Nat.sub_le t _)
      (Nat.le_trans (Nat.le_add_right ..) upper))).2 (mono (Nat.le_refl _) upper).2).mp eq
    have agree (v : Nat) (lo : t - (n-1) ≤ v) (hi : v ≤ t+(n-1)) :
        observe divide n v = observe divide n (t-(n-1)) :=
      Nat.le_antisymm (Nat.le_trans (mono hi upper).1 (Nat.le_of_eq endpoint.symm))
        (mono lo (Nat.le_trans hi upper)).1
    exact (agree t (Nat.sub_le ..) (Nat.le_add_right ..)).trans
      (agree s (Nat.sub_le_iff_le_add.mpr b) a).symm
  · rfl

end AsIf.Optimizations.OrderedStripes
