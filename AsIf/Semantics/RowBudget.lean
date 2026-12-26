import AsIf.Semantics.AdaptiveRows
import AsIf.Semantics.Block

/-!
An experiment starts with a set of possible schedules. Each observation
restricts that set before the next decision. A pulse asks whether a given
row is fresh. An image observes every row but uses just one of m labels
per input row. An arbitrary b-bit message may resolve residual ambiguity
at a leaf. No earlier decision sees that message.
-/

namespace AsIf.Observation.Carry

/-- There is a deterministic experiment recovering the profile on S.
The budgets d (images) and k (pulses) can be left unspent. The predicate
allow restricts pulse locations, for example to a list fixed in advance. -/
inductive Budget (m n b : Nat) (allow : Nat → Prop) :
    Nat → Nat → (Schedule → Prop) → Prop where
  | done {d k : Nat} {S : Schedule → Prop} (send : Schedule → Fin (2^b))
      (ok : ∀ p r, S p → S r → send p = send r → profile n p = profile n r) :
      Budget m n b allow d k S
  | paint {d k : Nat} {S : Schedule → Prop} (x : Sample (Fin m))
      (next : ∀ y, Budget m n b allow d k (fun p => S p ∧ image n copy x p = y)) :
      Budget m n b allow (d+1) k S
  | pulse {d k : Nat} {S : Schedule → Prop} (i : Fin n) (allowed : allow i.val)
      (next : ∀ y, Budget m n b allow d k (fun p => S p ∧ profile n p i = y)) :
      Budget m n b allow d (k+1) S

/-- Free initial observations at the places listed in L.
Repeated, out-of-range and row-zero positions give no information. -/
def known (n : Nat) (L : List Nat) (h p : Schedule) :=
  ∀ i : Fin n, i.val ∈ L → profile n p i = profile n h i

def available (n : Nat) (L : List Nat) :=
  (List.range n).filter (fun j => decide (j = 0 ∨ j ∉ L))

/-- Count only the unknown decisions up to and including this row. -/
def rank (L : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i+1 ∈ L then rank L i else rank L i + 1

theorem rank_le {i j : Nat} (L : List Nat) (le : i ≤ j) : rank L i ≤ rank L j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

theorem rank_lt {i j : Nat} {L : List Nat} (lt : i < j) (free : j ∉ L) :
    rank L i < rank L j := by
  obtain _ | j := j
  · omega
  rw [rank,ite_eq_right free]
  exact Nat.succ_le_succ (rank_le _ (by omega))

theorem available_length (L : List Nat) (n : Nat) :
    (available (n+1) L).length = rank L n + 1 := by
  induction n with
  | zero => simp [available,rank]
  | succ n ih =>
    unfold available at ih ⊢
    rw [List.range_succ,List.filter_append,List.length_append,ih,rank]
    by_cases h : n+1 ∈ L <;> simp [h]

theorem rank_bound {n i : Nat} (L : List Nat) (hi : i < n) :
    rank L i < (available n L).length := by
  obtain _ | n := n
  · omega
  rw [available_length]
  exact Nat.lt_succ_of_le (rank_le _ (by omega))

@[simp] theorem rank_empty (j : Nat) : rank [] j = j := by
  induction j <;> simp_all [rank]

end AsIf.Observation.Carry
