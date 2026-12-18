import AsIf.Optimizations.IoUScan

/-!
Skip a stable score sort when adjacent ordered comparisons certify
that the original indices already have the required order. Equality of
scores includes a pair of opposite zeros. A NaN prevents certification
unless there is only one entry. In that case the only permutation is
the identity, regardless of how the sort treats NaNs.
-/

namespace AsIf.NMS
open Ordered

/-- `a ≥ b` as an ordered floating-point comparison. -/
def descending (f : Format) (a b : Nat) :=
  decide (0 < word f b ∧ word f b ≤ word f a)

def sorted (f : Format) (score : Nat → Nat) (n : Nat) :=
  (List.range (n-1)).all fun i => descending f (score i) (score (i+1))

/-- Sort descending, NaNs first, breaking ties by original position. -/
def scoreKey (f : Format) (x : Nat) :=
  if word f x = 0 then top f + 1 else word f x

def Before (f : Format) (score : Nat → Nat) (i j : Nat) :=
  scoreKey f (score j) < scoreKey f (score i) ∨
    (scoreKey f (score j) = scoreKey f (score i) ∧ i ≤ j)

def Stable (f : Format) (score : Nat → Nat) (n : Nat) (ids : List Nat) :=
  ids.Perm (List.range n) ∧ ids.Pairwise (Before f score)

variable {f : Format} {score : Nat → Nat} {n : Nat}

theorem adjacent (ok : sorted f score n = true) {i j : Nat} (ij : i ≤ j) (hi : j < n) :
    scoreKey f (score j) ≤ scoreKey f (score i) := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases eq : i = j+1
    · simp [eq]
    have h := List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
    rw [descending, decide_eq_true_eq] at h
    apply Nat.le_trans _ (ih (by omega) (by omega))
    rw [scoreKey, scoreKey, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h.2

theorem sorted_identity {ids : List Nat} (ok : sorted f score n = true)
    (stable : Stable f score n ids) : ids = List.range n := by
  apply stable.1.eq_of_pairwise _ stable.2
  · apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt
    have := adjacent ok (Nat.le_of_lt lt) (List.mem_range.mp hj)
    unfold Before
    omega
  · intro i j _ _ a b
    unfold Before at a b
    omega

namespace IoU
open Division.Promote

/-- A concrete stable sort implementation is still an external premise.
The adjacent comparison fast path may bypass that implementation. -/
theorem sorted_scan {nan ext : Nat} (hn : F.inf < nan % F.sign) (bn : nan < 2*F.sign)
    (he : G.inf < ext % G.sign) (u : Wide) (boxes : Nat → Rect)
    (order : Nat → Nat) (schedule : Schedule) (policy : Policy)
    (stable : Stable F score n ((List.range n).map order)) (attempt : Bool) :
    scan nan ext u boxes (if attempt && sorted F score n then id else order) n schedule policy =
      scalar (fun i j => original nan ext u (boxes i) (boxes j))
        ((List.range n).map order) (fun _ => false) := by
  rw [scan_correct hn bn he]
  split
  · rename_i ok
    rw [List.map_id, sorted_identity (Bool.and_eq_true_iff.mp ok).2 stable]
  · rfl

end IoU
end AsIf.NMS
