import AsIf.Optimizations.DividePromote
import AsIf.Optimizations.ChainCheck

/-!
The LLVM predicates handled by the quotient rewrite. Moving a positive
inclusive threshold to its predecessor works even when the original
threshold is infinity. The predicate complement must include unordered.
-/

namespace AsIf.Division
open Ordered

def compare (f : Format) (p : BitVec 4) (x y : Nat) :=
  Relation.test p (Chain.compare (f.rank x) (f.rank y))

theorem compare_gt (f : Format) (x y : Nat) :
    compare f 2 x y = gt f x y := by
  rw [compare, Chain.compare_key, gt, word, word]
  split
  · simp [Relation.test]; omega
  split
  · simp [Relation.test]; omega
  split <;> simp [Relation.test] <;> omega

def predicate (inclusive invert swap : Bool) : BitVec 4 :=
  let base := if swap then (if inclusive then 5#4 else 4#4)
              else (if inclusive then 3#4 else 2#4)
  if invert then ~~~base else base

def reference (f : Format) (p : BitVec 4) (swap : Bool) (q y : Nat) :=
  if swap then compare f p y q else compare f p q y

theorem normalize {f : Format} {c : Nat} (hc : c < f.inf)
    (inclusive invert swap : Bool) (q : Nat) :
    (if invert then !gt f q c else gt f q c) =
      reference f (predicate inclusive invert swap) swap q (c + inclusive.toNat) := by
  have edge (k : Nat) (hk : k ≤ f.inf) : key (f.rank k) = zero f + k :=
    word_pack f false hk
  have a := edge c (Nat.le_of_lt hc)
  have b := edge (c+1) hc
  have p : 0 < zero f := Nat.succ_pos _
  cases inclusive <;> cases invert <;> cases swap <;>
    simp only [gt, word, reference, compare, Chain.compare_key, predicate,
      Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, a, b]
  all_goals
    split
    · simp [Relation.test] <;> omega
    split
    · simp [Relation.test] <;> omega
    split <;> simp [Relation.test] <;> omega

theorem verified {f g : Format} {c q a b : Nat} (hc : c < f.inf)
    (inclusive invert swap : Bool) (correct : gt g a b = gt f q c) :
    (if invert then !compare g 2 a b else compare g 2 a b) =
      reference f (predicate inclusive invert swap) swap q (c + inclusive.toNat) := by
  rw [compare_gt, correct, normalize hc]

/-- Normalize the predicate at the original **double** precision before
flooring the strict threshold. This includes inclusive comparisons with
a double lying strictly between two consecutive binary32 values. -/
theorem Promote.verified {g : Format} {a b c nan ext : Nat}
    {u : Promote.Wide} {x y : Promote.Word}
    (ok : Promote.accept u = true) (cut : (Promote.floor32 u).toNat = c)
    (bound : nan < 2*Promote.F.sign) (wide : Promote.G.inf < ext % Promote.G.sign)
    (inclusive invert swap : Bool)
    (correct : gt g a b = gt Promote.F (divide Promote.F nan x.toNat y.toNat) c) :
    (if invert then !compare g 2 a b else compare g 2 a b) =
      reference Promote.G (predicate inclusive invert swap) swap
        (Odd.widen single.toExtension ext (divide Promote.F nan x.toNat y.toNat))
        (u.toNat + inclusive.toNat) := by
  have lt := Nat.lt_of_lt_of_le ((Promote.accepted u).mp ok).2 Promote.float_double.limit
  have eq := Promote.floor32_gt bound wide x y u ok
  rw [cut] at eq
  exact Division.verified lt inclusive invert swap (correct.trans eq)

end AsIf.Division
